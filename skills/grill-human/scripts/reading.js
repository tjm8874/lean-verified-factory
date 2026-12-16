for (const group of paths) {
  const section = document.getElementById(group.id)
  const fig = section.querySelector('figure')
  const rows = [...section.querySelectorAll('.examples tbody tr')]
  rows.forEach((row, i) => {
    const trace = group.paths[i]
    row.setAttribute('tabindex', '0')
    row.setAttribute(
      'aria-label',
      [...row.cells].map((c) => c.textContent).join('、') + '。判定の経路を表示',
    )
    const show = () => {
      const off = row.classList.contains('marked')
      for (const other of rows) other.classList.toggle('marked', !off && other === row)
      fig.classList.toggle('selected', !off)
      const nodes = [...fig.querySelectorAll('g.node')]
      const result = nodes.find(
        (n) => n.dataset.node.startsWith('A') && n.textContent.replace(/\s/g, '') === trace.outcome,
      )
      const path = [...trace.nodes, result?.dataset.node]
      for (const node of nodes) node.classList.toggle('on', !off && path.includes(node.dataset.node))
      for (const edge of fig.querySelectorAll('path.flowchart-link')) {
        const source = edge.dataset.source ?? edge.id.split('_')[1]
        const target = edge.dataset.target ?? edge.id.split('_')[2]
        const idx = path.indexOf(source)
        edge.classList.toggle('route', !off && idx >= 0 && path[idx + 1] === target)
      }
      for (const step of section.querySelectorAll('[data-step]'))
        step.classList.toggle('highlight', !off && path.includes(step.dataset.step))
      section.querySelector('.selection').textContent = off
        ? ''
        : '例 ' +
          (i + 1) +
          '　' +
          trace.nodes.map((n) => '判定' + n.slice(1)).join(' → ') +
          ' → ' +
          trace.outcome
      if (!off) {
        fig.scrollIntoView({ block: 'center', behavior: 'instant' })
        if (result && fig.scrollWidth > fig.clientWidth) {
          const dest = result.getBoundingClientRect(),
            frame = fig.getBoundingClientRect()
          fig.scrollLeft += dest.left + dest.width / 2 - frame.left - frame.width / 2
        }
      }
    }
    row.addEventListener('click', show)
    row.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter' || ev.key === ' ') {
        ev.preventDefault()
        show()
      }
    })
  })
}
const index = [...document.querySelectorAll('nav a')]
const chapters = [...document.querySelectorAll('section')]
function chapter() {
  const pos = chapters.reduce((id, s, i) => (s.getBoundingClientRect().top < 170 ? i : id), 0)
  index.forEach((a, i) => a.classList.toggle('current', i === pos))
}
document.addEventListener('scroll', chapter, { passive: true })
chapter()

function openAnchor() {
  const target = document.getElementById(location.hash.slice(1))
  if (target?.tagName === 'DETAILS') target.open = true
}
window.addEventListener('hashchange', openAnchor)
openAnchor()
