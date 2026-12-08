# Gödel–Kleene incompleteness for a pure Lisp, in 178 lines of Lean

> [!IMPORTANT]
> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> repository was built with heavy AI assistance from the Gemini, Claude and Codex model families
> across design, proofs, Lean 4 formalization and writing. No human mathematician has reviewed it.
> Lean 4 checks every theorem named below using only `propext` and `Quot.sound` (no
> `Classical.choice`). Read the definitions with that in mind; a theorem is only as good as the
> statement it proves. Yale Thomas takes responsibility for the repository and its text.

The [interactive browser lab](https://yalethom.as/math-godel/) runs the diagonal program `D V`
on the same seven-form evaluator: a sound checker that misses its own diagonal sentence, a lying
checker whose false certificate makes `D V` stop, and a patched checker that certifies the
previous rung while missing its own. For offline use, open [`lab/index.html`](lab/index.html)
directly; it makes no network requests.

## The Lisp

Programs and data are the same S-expressions (`nil`, `atom s`, `cons a d`), and the atom `x`
names the single input. `eval` takes fuel and knows seven forms: `quote`, `car`, `cdr`, `cons`,
`eq`, `if` and `run`. Because `run p a` evaluates `p` to code and runs it on the value of `a`,
self-application gives loops and a universal interpreter. A program halts on an input if some
fuel budget yields a value; a checker `V` reads `(p x c)` with unary certificate `c` and accepts
by returning anything other than `nil`.

```lean
def Sound (V : Sexp) : Prop := ∀ p x c, Accepts V p x c → ¬ Halts p x
theorem first_incompleteness {V} (hT : Total V) (hS : Sound V) :
    ¬ Halts (D V) (D V) ∧ ∀ c, ¬ Accepts V (D V) (D V) c
theorem no_halting_decider (H : Sexp) : ¬ Decides H
```

## What Lean proves

Six files total 545 lines on Lean's `Init` alone (no Mathlib, no `sorry`, no custom axioms):

- [`Godel.lean`](Godel.lean) (178 lines): the seven-form Lisp, `diagonal`, `first_incompleteness`
  and `no_halting_decider`. For any total, sound checker `V`, `D V` on itself never halts and `V`
  accepts no certificate for that fact; a halting decider would yield a total, sound and complete
  checker, so none exists.
- [`Demo.lean`](Demo.lean) (63 lines): a total, sound checker `demoV` that certifies `(run x x)`
  on itself, its incompleteness instance (`demoV_incompleteness`), the printer and `trace`.
- [`Recursion.lean`](Recursion.lean) (72 lines): Kleene's recursion theorem (`kleene_fix`), an
  explicit quine (`quine_runs`) and Rice's theorem (`rice`, `no_outputs_t_decider`).
- [`Tower.lean`](Tower.lean) (63 lines): the escape ladder (`patch`, `tower_incompleteness`);
  patching a checker with its missed sentence preserves totality and soundness, certifies the old
  sentence and yields a new missed sentence roughly sixfold larger.
- [`Rosser.lean`](Rosser.lean) (134 lines): computational Rosser (`rosser_incompleteness`),
  replacing soundness with consistency (`consistent_not_sound`). A total, consistent checker
  satisfying `Sigma1Complete` certifies neither a `nil` nor a `t` return for `R V` on itself, and
  `R V` diverges. `Sigma1Complete` is assumed; this repository builds no checker satisfying it.
- [`Main.lean`](Main.lean) (35 lines): the `demo` executable.

## Checking

Requires Lean 4.34.1 (`leanprover/lean4:v4.34.1`).

```sh
./scripts/check.sh
lake exe demo
```

`./scripts/check.sh` rejects dependencies, foreign imports and escape hatches (`sorry`, `admit`,
`native_decide`, custom axioms), rebuilds from clean with warnings as errors, audits the axioms
of twelve named theorems, runs the demo and prints line counts. `lake exe demo` runs `demoV`, the
step-by-step search trace, the quine and the escape-ladder sizes; finite fuel runs illustrate the
theorems proved in Lean.

## License

Code is MIT; text is CC BY 4.0; the embedded Geist fonts in `lab/index.html` are under SIL OFL 1.1. See [LICENSE](LICENSE).
