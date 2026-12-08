import Godel

/-!
# Kleene's recursion theorem, a quine and Rice's theorem

`fix F` is a program that, on input `x`, runs `F` on the two-element list `(fix F x)`: it hands
`F` its own source. It uses the same `(run (quote G) (cons (quote G) …))` self-application as
`D V`, except that `G` rebuilds the whole of `fix F` as data. Rice's theorem follows by the usual
diagonal: a program that asks the decider about itself and then does the opposite.
-/

namespace Sexp

/-- `quoted e` is code that evaluates to `(quote v)`, where `v` is the value of `e`. -/
def quoted (e : Sexp) : Sexp := ⟪"cons", ⟪"quote", "quote"⟫, ⟪"cons", e, nil⟫⟫

/-- `fix F = (run (quote G) (cons (quote G) (cons x ())))`; `G` rebuilds that text from its own
code `g` and runs `F` on `(fix F x)`. -/
def fix (F : Sexp) : Sexp := ⟪"run", ⟪"quote", fix.G F⟫, ⟪"cons", ⟪"quote", fix.G F⟫, ⟪"cons", "x", nil⟫⟫⟫
where
  self : Sexp := ⟪"cons", ⟪"quote", "run"⟫, ⟪"cons", quoted ⟪"car", "x"⟫, ⟪"cons",
    ⟪"cons", ⟪"quote", "cons"⟫, ⟪"cons", quoted ⟪"car", "x"⟫, ⟪"cons", ⟪"quote", ⟪"cons", "x", nil⟫⟫, nil⟫⟫⟫,
    nil⟫⟫⟫
  G (F : Sexp) : Sexp := ⟪"run", ⟪"quote", F⟫, ⟪"cons", self, ⟪"cons", ⟪"car", ⟪"cdr", "x"⟫⟫, nil⟫⟫⟫

theorem run_quote_iff {q y x w v} (hy : y ⬝ x ⇓ w) : (⟪"run", ⟪"quote", q⟫, y⟫ ⬝ x ⇓ v) ↔ (q ⬝ w ⇓ v) :=
  ⟨fun ⟨_, h⟩ => let ⟨_, _, _, _, hq, hw, h⟩ := run_inv h; by
    cases det hq quote_runs; cases det hw hy; exact ⟨_, h⟩, runs_run quote_runs hy⟩

theorem if_iff {c a b x r v} (hc : c ⬝ x ⇓ r) :
    (⟪"if", c, a, b⟫ ⬝ x ⇓ v) ↔ ((if r = nil then b else a) ⬝ x ⇓ v) :=
  ⟨fun ⟨_, h⟩ => let ⟨_, _, _, hr, h⟩ := if_inv h; by cases det hr hc; exact ⟨_, h⟩, runs_if hc⟩

/-- **Kleene's recursion theorem.** `fix F` behaves exactly as `F` given `fix F`'s own source. -/
theorem kleene_fix (F x v : Sexp) : (fix F ⬝ x ⇓ v) ↔ (F ⬝ ⟪fix F, x⟫ ⇓ v) :=
  (run_quote_iff ⟨4, rfl⟩).trans (run_quote_iff ⟨12, rfl⟩)

/-- A quine: `fix (car x)` ignores its input and returns its own source. -/
def quine : Sexp := fix ⟪"car", "x"⟫

theorem quine_runs (x : Sexp) : quine ⬝ x ⇓ quine := (kleene_fix _ x _).2 ⟨2, rfl⟩

/-- `P` depends only on input–output behavior. -/
def Extensional (P : Sexp → Prop) : Prop := ∀ p q, (∀ x v, (p ⬝ x ⇓ v) ↔ (q ⬝ x ⇓ v)) → P p → P q

/-- `H` decides `P`: on every program `p` it returns a non-`nil` value exactly when `P p`. -/
def DecidesProp (H : Sexp) (P : Sexp → Prop) : Prop := ∀ p, ∃ v, (H ⬝ p ⇓ v) ∧ (v ≠ nil ↔ P p)

/-- On `(self x)`: ask `H` about `self`; if yes behave like `b`, if no behave like `a`. -/
def contrary (H a b : Sexp) : Sexp :=
  ⟪"if", ⟪"run", ⟪"quote", H⟫, ⟪"car", "x"⟫⟫, ⟪"run", ⟪"quote", b⟫, arg⟫, ⟪"run", ⟪"quote", a⟫, arg⟫⟫
where arg : Sexp := ⟪"car", ⟪"cdr", "x"⟫⟫

theorem contrary_iff {H a b e x r v} (hr : H ⬝ e ⇓ r) :
    (contrary H a b ⬝ ⟪e, x⟫ ⇓ v) ↔ ((if r = nil then a else b) ⬝ x ⇓ v) := by
  rw [contrary, if_iff (runs_run quote_runs ⟨2, rfl⟩ hr)]
  by_cases r0 : r = nil <;> simp only [r0, ↓reduceIte] <;> exact run_quote_iff ⟨3, rfl⟩

/-- **Rice's theorem.** No program decides a nontrivial extensional property of programs. -/
theorem rice {P : Sexp → Prop} (hExt : Extensional P) {a b : Sexp} (ha : P a) (hb : ¬ P b) (H : Sexp) :
    ¬ DecidesProp H P := fun hH => by
  obtain ⟨r, hr, hd⟩ := hH (fix (contrary H a b))
  have he x v := (kleene_fix _ x v).trans (contrary_iff (a := a) (b := b) (x := x) (v := v) hr)
  by_cases r0 : r = nil <;> simp only [r0, ↓reduceIte] at he
  · exact hd.2 (hExt a _ (fun x v => (he x v).symm) ha) r0
  · exact hb (hExt _ b he (hd.1 r0))

/-- No program decides whether a program outputs `t` on `()`. -/
theorem no_outputs_t_decider (H : Sexp) : ¬ DecidesProp H (fun p => p ⬝ nil ⇓ "t") :=
  rice (fun _ _ h => (h nil "t").1) quote_runs (b := nil) (fun h => nomatch det (n := 1) rfl h) H

end Sexp
