// Save actual Mermaid SVGs in a stand-alone reading guide. Build input is trusted.
import { createRequire } from 'node:module'
import { readFile, writeFile } from 'node:fs/promises'
import { createHash } from 'node:crypto'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { join } from 'node:path'
const req = createRequire(import.meta.url)
const here = fileURLToPath(new URL('.', import.meta.url))
const book = process.argv[2]
if (!book) throw Error('Usage: node preview.mjs <trusted-bundle>')
const read = (base, path) => readFile(join(base, path), 'utf8')
const { marked } = await import(pathToFileURL(req.resolve('marked')).href)
const { chromium } = req('playwright')
const lib = process.env.MERMAID_JS || req.resolve('mermaid/dist/mermaid.min.js')
const md = await read(book, 'guide.md')
const trace = JSON.parse(await read(book, 'trace.json'))
const src = await read(book, 'Design.lean')
const proof = await read(book, 'Equivalence.lean')
const words = JSON.parse(await read(book, 'glossary.json'))
const loop = trace.namespace === 'LeanRein.LoopGuards'
const brand = loop ? 'LeanRein' : 'Factory'
const hash = (x) => createHash('sha256').update(x).digest('hex')
if (
  trace.markdown_sha256 !== hash(md) ||
  trace.source_sha256 !== hash(src) ||
  trace.glossary_sha256 !== hash(await read(book, 'glossary.json')) ||
  trace.proof_sha256 !== hash(proof)
)
  throw Error('Stale inputs, regenerate first')
const esc = (x) => x.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
const browser = await chromium.launch({
  headless: true,
  executablePath: process.env.CHROME_BIN || undefined,
})
try {
  const page = await browser.newPage({ viewport: { width: 1440, height: 1100 } })
  await page.route('**/*', (r) => r.abort())
  await page.setContent('<!doctype html><html lang="ja"><meta charset="utf-8"><body></body></html>')
  await page.addScriptTag({ path: lib })
  const blocks = md
    .split('```mermaid\n')
    .slice(1)
    .map((x) => x.split('\n```')[0])
  if (blocks.length !== 1 + words.rules.length) throw Error('Incorrect number of figures')
  const diagrams = await page.evaluate(async (texts) => {
    mermaid.initialize({
      startOnLoad: false,
      securityLevel: 'strict',
      theme: 'base',
      deterministicIds: true,
      deterministicIDSeed: 'lean-design',
      fontFamily: '"Hiragino Sans","Yu Gothic",sans-serif',
      themeVariables: {
        primaryTextColor: '#133b48',
        primaryColor: '#eff6f7',
        primaryBorderColor: '#7d9ca3',
        lineColor: '#527982',
        edgeLabelBackground: '#ffffff',
        fontSize: '16px',
      },
      htmlLabels: false,
      flowchart: {
        htmlLabels: false,
        curve: 'basis',
        padding: 15,
        rankSpacing: 40,
        nodeSpacing: 24,
        diagramPadding: 12,
        useMaxWidth: false,
        wrappingWidth: 320,
      },
    })
    const result = []
    for (const [i, text] of texts.entries()) {
      await mermaid.parse(text)
      const { svg } = await mermaid.render('flow' + i, text)
      const div = document.createElement('div')
      div.innerHTML = svg
      const diagram = div.querySelector('svg')
      diagram.removeAttribute('height')
      diagram.setAttribute(
        'width',
        String(Math.ceil(+diagram.getAttribute('viewBox').split(' ')[2] * 1.04)),
      )
      diagram.removeAttribute('style')
      const nodes = [...diagram.querySelectorAll('g.node')]
      if (!nodes.length || diagram.querySelector('script,foreignObject,.error-icon'))
        throw Error('failed to draw ' + i)
      for (const item of nodes) {
        const code = item.id.match(/flowchart-([A-Z0-9]+)-/)?.[1]
        if (!code) throw Error('no original ID: ' + item.id)
        item.dataset.node = code
        if (code.startsWith('R')) {
          const a = document.createElementNS('http://www.w3.org/2000/svg', 'a')
          a.setAttribute('href', '#rule-' + code.slice(1))
          item.replaceWith(a)
          a.append(item)
        }
      }
      result.push(diagram.outerHTML)
    }
    return result
  }, blocks)
  const data = []
  const expectedTables = {}
  const contents = md.slice(md.indexOf('## 全体図')).split(/<a id="[^"]+"><\/a>\n\n/)
  const keys = ['全体図', ...words.rules.map((r) => 'rule-' + r.id), 'scope']
  const names = [
    '全体図',
    ...words.rules.map((r) => r.short || r.question),
    loop ? '定数と対象範囲' : '検証範囲',
  ]
  const chapters = []
  const toc = []
  for (const [i, raw] of contents.entries()) {
    const rule = words.rules[i - 1]
    const id = keys[i]
    let part = marked.parse(raw)
    const label = rule ? rule.id : i === 0 ? '00' : '＋'
    toc.push('<a href="#' + id + '"><i>' + label + '</i>' + esc(names[i]) + '</a>')
    if (diagrams[i]) {
      const title = esc(rule?.question || words.title + 'の全体図')
      const diagram = '<figure aria-label="' + title + '">' + diagrams[i] + '</figure>'
      let narrow = ''
      if (i === 0) {
        const overview = blocks[0]
        const labels = Object.fromEntries(
          [...overview.matchAll(/([A-Z0-9]+)\["([^"]+)"\]/g)].map((m) => [m[1], m[2]]),
        )
        const children = (key) =>
          [...overview.matchAll(/  ([A-Z0-9]+) --> ([A-Z0-9]+)/g)]
            .filter((m) => m[1] === key)
            .map((m) => m[2])
        narrow =
          '<div class="compact" aria-label="全体図"><b>' +
          esc(labels.T) +
          '</b>' +
          children('T')
            .map(
              (k) =>
                '<div><strong>' +
                esc(labels[k]) +
                '</strong>' +
                children(k)
                  .map((n) => '<a href="#rule-' + n.slice(1) + '">' + esc(labels[n]) + '</a>')
                  .join('') +
                '</div>',
            )
            .join('') +
          '</div>'
      }
      part = part.replace(
        /<pre><code class="language-mermaid">[\s\S]+?<\/code><\/pre>/,
        () => diagram + narrow,
      )
    }
    if (rule) {
      const r = trace.records[rule.name]
      const expressions = r.sentences.map((s, j) => ({ id: j + 1, text: s }))
      const paths = r.examples.map(([args, result]) => {
        const env = Object.fromEntries(rule.inputs.map((a, j) => [a.name, args[j]]))
        const visited = []
        let node = 1
        while (typeof node === 'number') {
          if (visited.length > r.decisions.length) throw Error('cycle')
          visited.push('Q' + node)
          const [[op, x, y], yes, no] = r.decisions[node - 1]
          let ok
          if (op === 'var') ok = env[x]
          else {
            const a = env[x[1]],
              b = y[0] === 'nat' ? y[1] : env[y[1]]
            ok = { lt: a < b, le: a <= b, gt: a > b, ge: a >= b, eq: a === b }[op]
          }
          if (typeof ok !== 'boolean') throw Error('unsupported predicate')
          node = ok ? yes : no
        }
        if (node !== result) throw Error('preview and Lean disagree')
        return { nodes: visited, outcome: rule.outcomes[result] }
      })
      const table = raw.split('\n\n').find((s) => s.startsWith('| 条件 | 結果 |\n'))
      const cells = table?.split('\n').slice(2).map((line) => line.slice(2, -2).split(' | '))
      if (!cells || cells.length !== r.path_coverage?.paths) throw Error('regenerate guide ' + id)
      expectedTables[id] = cells
      // Only the conditions column uses this delimiter. Keep one clause per line.
      part = part.replace(/<table>[\s\S]*?<\/table>/, (html) => html.replaceAll('、', '<br>'))
      data.push({ id, paths })
      const source = src
        .split('\n')
        .slice(r.start - 1, r.end)
        .join('\n')
      part = part.replace('<h3>判定の規則</h3>', '<div class="ruletext"><h3>判定の規則</h3>')
      part = part.replace(
        '<h3>境界での動作例</h3>',
        '</div><h3>境界での動作例</h3><p class="hint">行を選ぶと、判定の経路が図に表示されます。</p>',
      )
      part = part.replace('</figure>', '</figure><div class="selection" aria-live="polite"></div>')
      for (const e of expressions) {
        const target = '<p>' + esc(e.text) + '</p>'
        if (!part.includes(target)) throw Error('missing sentence ' + e.text)
        part = part.replace(
          target,
          '<p data-step="Q' + e.id + '"><b>' + e.id + '</b>' + esc(e.text.split('　')[1]) + '</p>',
        )
      }
      part = part.replaceAll(
        'href="Design.lean#L' + r.start + '-L' + r.end + '"',
        'href="#source-' + id + '"',
      )
      part = part.replaceAll('href="Equivalence.lean"', 'href="#proof"')
      part +=
        '<details id="source-' +
        id +
        '"><summary>Lean の定義を開く　' +
        r.start +
        '–' +
        r.end +
        ' 行</summary><pre><code>' +
        esc(source) +
        '</code></pre></details>'
    }
    if (id === 'scope')
      part +=
        '<details id="proof"><summary>判定文と Lean の一致を示す証明を開く</summary><pre><code>' +
        esc(proof) +
        '</code></pre></details>'
    part = part
      .replaceAll('<table>', '<div class="wide"><table>')
      .replaceAll('</table>', '</table></div>')
    if (rule) {
      part = part
        .replace('<div class="wide"><table>', '<div class="conditions"><table>')
        .replace('<div class="wide"><table>', '<div class="wide examples"><table>')
    }
    chapters.push(
      '<section id="' +
        id +
        '" class="' +
        (rule ? 'chapter' : i === 0 ? 'overview' : 'scope') +
        '">' +
        part +
        '</section>',
    )
  }
  const head =
    '<!doctype html><html lang="ja"><head><link rel="icon" href="data:,"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>' +
    esc(words.title) +
    ' | ' +
    brand +
    '</title><style>' +
    (await read(here, 'reading.css')) +
    '</style></head>'
  const nav =
    '<aside><div class="brand"><span>' +
    brand +
    '</span><small>詳細設計書</small></div><nav aria-label="目次">' +
    toc.join('') +
    '</nav><p class="meta">' +
    (loop ? 'LoopGuards.lean' : 'Design.lean') +
    '<br>' +
    esc(trace.revision?.slice(0, 7) || trace.source_sha256.slice(0, 10)) +
    '</p></aside>'
  const intro =
    '<header><p>' +
    brand +
    '　/　判定規則</p><h1>' +
    esc(words.title).replace('をいつ', 'を<wbr>いつ') +
    '</h1></header>'
  const interactive =
    '<script>const paths=' +
    JSON.stringify(data).replaceAll('<', '\\u003c') +
    '\n' +
    (await read(here, 'reading.js')) +
    '</script>'
  const html =
    head +
    '<body>' +
    nav +
    '<main>' +
    intro +
    chapters.join('') +
    '</main>' +
    interactive +
    '</body></html>'
  if (html.includes('language-mermaid')) throw Error('unrendered diagram')
  // Exercise every path in the generated HTML before publishing the optional viewer.
  const reader = await browser.newPage()
  const errors = []
  reader.on('pageerror', (e) => errors.push(e.message))
  await reader.route('**/*', (r) => r.abort())
  await reader.setContent(html)
  for (const width of [1280, 390]) {
    await reader.setViewportSize({ width, height: 860 })
    await reader.evaluate(({ groups, tables }) => {
      if (document.documentElement.scrollWidth > innerWidth + 1) throw Error('page overflow')
      for (const a of document.querySelectorAll('a[href^="#"]')) {
        const fragment = decodeURIComponent(a.getAttribute('href').slice(1))
        if (!document.getElementById(fragment)) throw Error('missing anchor ' + fragment)
      }
      for (const group of groups) {
        const section = document.getElementById(group.id)
        const table = section.querySelector('.conditions')
        const values = [...table.querySelectorAll('tbody tr')].map((row) =>
          [...row.cells].map((cell) => cell.innerText.replaceAll('\n', '、')),
        )
        if (
          JSON.stringify(values) !== JSON.stringify(tables[group.id]) ||
          table.scrollWidth > table.clientWidth + 1 ||
          table.querySelector('[tabindex]')
        ) throw Error('incorrect or overflowing conditions in ' + group.id)
        const rows = section.querySelectorAll('.examples tbody tr')
        if (rows.length !== group.paths.length) throw Error('missing example in ' + group.id)
        for (const [i, path] of group.paths.entries()) {
          const row = rows[i]
          row.click()
          const visible = [...section.querySelectorAll('[data-step].highlight')].map(
            (x) => x.dataset.step,
          )
          const out = section.querySelector('g.node.on[data-node^="A"]')
          if (
            out?.textContent.replace(/\s/g, '') !== path.outcome ||
            row.lastElementChild.textContent.trim() !== path.outcome ||
            visible.join() !== path.nodes.join() ||
            section.querySelectorAll('path.route').length !== path.nodes.length ||
            section.querySelectorAll('g.node.on').length !== path.nodes.length + 1
          )
            throw Error('wrong path in ' + group.id + ' example ' + (i + 1))
          row.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter' }))
          if (section.querySelector('.marked,.highlight,.route')) throw Error('selection did not reset')
        }
      }
    }, { groups: data, tables: expectedTables })
  }
  if (errors.length) throw Error(errors.join('\n'))
  await writeFile(join(book, 'guide.html'), html, { flag: 'wx' })
  console.log(
    'Rendered ' +
      diagrams.length +
      ' Mermaid diagrams and ' +
      data.flatMap((d) => d.paths).length +
      ' cases.',
  )
} finally {
  await browser.close()
}
