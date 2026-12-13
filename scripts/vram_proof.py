"""Produce proof terms for the pinned Profile v2 budget MIR shapes."""

from io import StringIO

from check_vram import EX, require

UNITS = EX / "units"


def template(name):
    return (UNITS / (name + ".lean.in")).read_text()


def header():
    core = (EX / "Core.lean").read_text()
    return template("Imports") + "".join(
        line for line in core.splitlines(True) if not line.startswith("#print")
    )


def single(folder, name):
    common = template("Common")
    if name == "max_fit_layers":
        spec = template("LayerSpec")
        proof = common.split("theorem binary_ok")[0] + template("Division")
    else:
        op = name.removeprefix("saturating_")
        spec = template("SaturationSpec")
        proof = common.split("theorem tag_inv")[0] + template("Saturation") + "\n"
        if op != "sub":
            symbol = {"add": "+", "mul": "*"}[op]
            bits = f"(min 18446744073709551615 (a.bits.toNat {symbol} b.bits.toNat))"
            spec = spec.replace("(a.bits.toNat - b.bits.toNat)", bits)
            proof = (
                proof.replace("SaturatingSub", "Saturating" + op.title())
                .replace("Word64.sub m a b", f"Word64.{op} m a b")
                .replace("(a.bits.toNat - b.bits.toNat)", bits)
                .replace("(a-b)", f"(min limit (a{symbol}b))")
            )
    (folder / "Spec.lean").write_text(spec)
    (folder / "Proof.lean").write_text(header() + proof + template("Verify"))


def planner(folder, body, gen, fits):
    args = list("vhxyrs" if fits else "vhrs")
    N = len(args)
    arglist = ", ".join(".scalar " + a for a in args)
    spec = (EX / "Replay.lean").read_text().split("def cap")[1].split("def tag")[0]
    spec = (
        """prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def cap"""
        + spec
        + """def wordVal (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def goal (p : Program) (q : Query) : Prop :=
  match q.args with
  | ["""
        + arglist
        + """, .enumVal _ tag] =>
    let z := budget """
        + " ".join(a + ".bits.toNat" if a in args else "0" for a in "vhxyrs")
        + """ (tag == 1)
    BehaviorV2 (entryProgForBody p 0) q
      (.returned ⟨"""
        + (".bool z.2.2" if fits else ".tuple [wordVal z.1, wordVal z.2.1]")
        + """, q.callerMem⟩)
  | _ => False
def specs : SpecsV2 := ⟨fun _ _ => True, fun p =>
  ∃ body, Trusted.MirSemantics.getElem? p.bodies 0 = some body ∧
  ∀ q : Query, ValidEntryArgsV2 body q → goal p q⟩
end Spec
"""
    )
    if gen:
        spec = spec.replace(".enumVal _ tag", ".bool tag").replace("(tag == 1)", "tag")
    (folder / "Spec.lean").write_text(spec)
    out = StringIO()

    def emit(s):
        print(s, file=out)

    emit(header() + template("Common"))
    emit("set_option maxRecDepth 6000\nset_option maxHeartbeats 12000000")
    emit("""theorem correct (q : Query) (hvalid : ValidEntryArgsV2 body_0 q) :
    WellFormedV2 (entryProgForBody program 0) q ∧ Spec.goal program q := by
  let p := entryProgForBody program 0
  let cm := q.callerMem
  let m := entryMemoryWithCaller cm
  let ctx : BodyCtx := ⟨program,0,body_0⟩
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hvalid""")
    emit(
        "  have hc : checkArgsMatchV2 q.args ["
        + "ty," * N
        + (".bool" if gen else "ty_0" if fits else "ty_1")
        + "] = true := hvalid.2.1"
    )
    for i, a in enumerate(args + ["tag"]):
        emit(f"  obtain ⟨val{a},tail{i},e{i},hval{a},hc⟩ := checkArgsMatchV2_cons_iff.mp hc")
        if a != "tag":
            emit(f"  obtain ⟨{a},rfl,h{a}⟩ := unpack hval{a}")
    if gen:
        emit("  obtain ⟨flag,rfl⟩ := checkValV2_bool_iff.mp hvaltag\n  unfold Spec.goal")
    else:
        emit("  obtain ⟨⟨i,lt⟩,rfl⟩ := tag_inv hvaltag\n  change i < 2 at lt\n  unfold Spec.goal")
    emit(
        "  rw [" + ", ".join(f"e{i}" for i in range(N + 1)) + ", checkArgsMatchV2_nil_iff.mp hc] at hi ⊢"
    )
    if gen:
        emit("  cases flag")
    else:
        emit("  have tags : i = 0 ∨ i = 1 := by omega\n  rcases tags with rfl | rfl")

    # Walk both successors. The emitted trace must typecheck against Captured.program.
    def walk(pc, r, steps, indent, tag):
        if len(steps) > 128:
            raise ValueError("non-acyclic or unexpected budget body")

        def line(s):
            emit(indent + s)

        b = body["blocks"][pc]
        for st in b["statements"]:
            proof = "rfl"
            if st["kind"] == "assign":
                x = st["value"]
                k = x["kind"]
                i = st["local"]
                if k == "use":
                    v = x["operand"]
                    if gen and v.get("local") == N + 1:
                        pass
                    elif v["kind"] == "constant":
                        r[i] = "false"
                    else:
                        a = r[v["local"]]
                        r[i] = a
                        proof = f"(evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk {a} (by omega)) rfl rfl))"
                if k == "binary":
                    a, c = r[x["left"]["local"]], r[x["right"]["local"]]
                    op = x["op"]
                    r[i] = (a, op, c)
                    steps.append((a, op, c))
                    continue
                if k == "aggregate_struct":
                    a, c = [r[z["local"]] for z in x["fields"]]
                    if tag:
                        r["shared"] = a
                    r[0] = f".tuple [.scalar (word {a}),.scalar (word {c})]"
                    line(f"have pair := pairchk (a:={a}) (b:={c}) (by omega) (by omega)")
                    proof = "(evalStepV2_assign_local rfl rfl rfl rfl (aggregate_ok rfl rfl pair) (writePlaceDestV2_immediate_ok (checkValV2_struct_iff.mpr ⟨_,rfl,pair⟩) rfl rfl))"
            steps.append(proof)
        t = b["terminator"]
        k = t["kind"]

        def go(n, sp=indent):
            walk(n, r.copy(), steps.copy(), sp, tag)

        if k == "goto":
            steps.append("rfl")
            go(t["block"])
        elif k == "core_call":
            a, c = [r[z["local"]] for z in t["args"]]
            i = t["dst"]["local"]
            op = "add" if fits else "sub"
            require(t["op"]["kind"] == "num_saturating_" + op, "unexpected core call")
            res = f"(min limit ({a}+{c}))" if fits else f"({a}-{c})"
            r[i] = res
            line(f"""have call{i} : execCoreCallWithMemOutcome m (.numSaturating{op.title()} .isize false)
{indent}    [(ty,.scalar (word {a})),(ty,.scalar (word {c}))] ty = .ok (.scalar (word {res})) m := by
{indent}  change CoreCallOutcome.ofExcept (call m (.numSaturating{op.title()} .isize false) {a} {c}) = _
{indent}  rw [Word64.{op} m {a} {c} (by omega) (by omega)]; rfl""")
            steps.append(
                f"(evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl call{i} (writePlaceV2_immediate_ok (chk {res} (by omega)) rfl rfl))"
            )
            go(t["target"])
        elif k == "switch_int" and pc == 0:
            steps.append("rfl")
            go(t["otherwise"] if gen and tag else t["targets"][tag][1])
        elif k in ["switch_int", "ret"]:
            idx = t["operand"]["local"] if k == "switch_int" else 0
            if isinstance(r[idx], tuple):
                a, op, c = r[idx]
                cmp = {"le": "≤", "ge": "≥", "gt": ">"}[op]
                line(f"by_cases cond{idx} : {a} {cmp} {c}")
                pos = steps.index((a, op, c))
                for truth in ["true", "false"]:
                    sp = indent + "  "
                    line(
                        "· "
                        + f"have bin{idx} : evalBinOp .{op} (.scalar (word {a})) (.scalar (word {c})) = .ok (.bool {truth}) := by"
                    )
                    emit(
                        sp
                        + f"  change Except.ok (Val.bool (decide (decodeScalar (word {a}) {cmp} decodeScalar (word {c})))) = _"
                    )
                    emit(
                        sp + f"  rw [decode {a} (by omega), decode {c} (by omega)]; congr 2; simp; omega"
                    )
                    steps[pos] = (
                        f"(evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl bin{idx}) (writePlaceDestV2_immediate_ok (checkValV2_bool_iff.mpr ⟨{truth},rfl⟩) rfl rfl))"
                    )
                    if k == "switch_int":
                        walk(
                            t["otherwise"] if truth == "true" else t["targets"][0][1],
                            r.copy(),
                            steps + ["rfl"],
                            sp,
                            tag,
                        )
                    else:
                        finish(steps, ".bool " + truth, sp, tag)
                    steps[pos] = (a, op, c)
            else:
                finish(steps, (".bool false" if fits else r[0]), indent, tag, r.get("shared"))
        else:
            raise ValueError(f"unexpected terminator {k}")

    def finish(steps, res, sp, tag, shared=None):
        def put(s):
            emit(sp + s)

        put("have traceOk : RunsV2 p (fun o => o = .returned ⟨" + res + ",cm⟩)")
        put(
            "    (stateV2 (frameV2 0 0 0 (initLocalsLoop body_0 ["
            + ",".join(".scalar (word " + a + ")" for a in args)
            + ("," + (".bool true" if tag else ".bool false") if gen else ",.enumVal et " + str(tag))
            + "] 0 body_0.locals)) cm m) :="
        )
        for z in steps:
            put("  runsV2_step " + z + " <|")
        put(
            "  runsV2_done (evalStepV2_return_entry_ok hvalid.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl"
        )
        put("have res := wellFormed_and_behaviorV2_of_runsV2 hi traceOk")
        put("refine ⟨res.1, ?_⟩")
        put("simp [" + ", ".join(f"vbits {a} h{a}" for a in args) + ", Spec.budget, Spec.cap]")
        if fits:
            expr = (
                "min v h > min 18446744073709551615 (min 18446744073709551615 (x+y) + max r s)"
                if tag
                else "v > min 18446744073709551615 (x+r) ∧ h > min 18446744073709551615 (y+s)"
            )
            put(
                f"have answer : decide ({expr}) = {res.split()[-1]} := by unfold limit at *; simp; omega"
            )
            put("rw [answer]" if tag else "rw [← Bool.decide_and, answer]")
        elif tag:
            put(f"rw [show min v h - max r s = {shared} by omega]")
        put("exact res.2")

    for tag in [0, 1]:
        if gen:
            emit("  · skip")
        else:
            emit(
                "  · let et : EnumTy := { id := 2437539816, discrWidth := .isize, discrSigned := true, tagRepr := .scalar .i8 false, discriminants := [0,1] }"
            )
        walk(0, dict(enumerate(args, 1)), [], "    ", tag)
    emit(template("Verify"))
    (folder / "Proof.lean").write_text(out.getvalue())
