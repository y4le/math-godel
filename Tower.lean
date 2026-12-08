import Demo

/-!
# The escape ladder

Adding the missed sentence to a checker does not escape incompleteness. `patch V` accepts
`(D V, D V, c)` outright and otherwise defers to `V`. It stays total and sound, and it certifies
what `V` could not; `first_incompleteness` then produces a new sentence `D (patch V)` it misses.
Iterating from `demoV` gives a tower of checkers, each blind to its own diagonal sentence.
-/

namespace Sexp

/-- On `(p x c)`: if `p` and `x` are both `D V`, return `t`; otherwise run `V`. -/
def patch (V : Sexp) : Sexp :=
  ⟪"if", ⟪"eq", ⟪"car", "x"⟫, ⟪"quote", D V⟫⟫,
    ⟪"if", ⟪"eq", ⟪"car", ⟪"cdr", "x"⟫⟫, ⟪"quote", D V⟫⟫, "t", V⟫, V⟫

theorem patch_runs {V p x y w} (hw : p = D V ∧ x = D V ∨ (V ⬝ ⟪p, x, y⟫ ⇓ w)) :
    patch V ⬝ ⟪p, x, y⟫ ⇓ if p = D V ∧ x = D V then "t" else w := by
  have hp' : ⟪"car", "x"⟫ ⬝ ⟪p, x, y⟫ ⇓ p := ⟨2, rfl⟩
  have hx' : ⟪"car", ⟪"cdr", "x"⟫⟫ ⬝ ⟪p, x, y⟫ ⇓ x := ⟨3, rfl⟩
  refine runs_if (runs_eq hp' quote_runs) ?_
  by_cases hp : p = D V
  · subst hp; simp only [↓reduceIte, true_and, reduceCtorEq] at hw ⊢
    refine runs_if (runs_eq hx' quote_runs) ?_
    by_cases hx : x = D V
    · subst hx; simp only [↓reduceIte, reduceCtorEq]; exact ⟨1, rfl⟩
    · simpa [hx] using hw
  · simpa [hp] using hw

theorem patch_accepts_diag (V : Sexp) : Accepts (patch V) (D V) (D V) 0 :=
  ⟨"t", by simpa using patch_runs (V := V) (w := nil) (.inl ⟨rfl, rfl⟩), nofun⟩

theorem patch_total {V} (hT : Total V) : Total (patch V) :=
  fun p x c => let ⟨_, hw⟩ := hT p x c; ⟨_, patch_runs (.inr hw)⟩

theorem patch_sound {V} (hT : Total V) (hS : Sound V) : Sound (patch V) := fun p x c ⟨v, ⟨_, h⟩, v0⟩ => by
  obtain ⟨w, hw⟩ := hT p x c
  cases det h (patch_runs (.inr hw))
  by_cases hpx : p = D V ∧ x = D V
  · obtain ⟨rfl, rfl⟩ := hpx; exact (first_incompleteness hT hS).1
  · simp only [hpx, ↓reduceIte] at v0; exact hS p x c ⟨w, hw, v0⟩

/-- `tower 0 = demoV`, `tower (n+1) = patch (tower n)`. -/
def tower : Nat → Sexp | 0 => demoV | n+1 => patch (tower n)

theorem tower_total_sound : ∀ n, Total (tower n) ∧ Sound (tower n)
  | 0 => ⟨demoV_total, demoV_sound⟩
  | n+1 => let ⟨hT, hS⟩ := tower_total_sound n; ⟨patch_total hT, patch_sound hT hS⟩

/-- **The ladder never ends.** Each rung is total and sound, the next rung certifies its diagonal
sentence, and that sentence is true and unprovable at its own rung. -/
theorem tower_incompleteness (n : Nat) :
    Total (tower n) ∧ Sound (tower n) ∧ Accepts (tower (n+1)) (D (tower n)) (D (tower n)) 0 ∧
      ¬ Halts (D (tower n)) (D (tower n)) ∧ ∀ c, ¬ Accepts (tower n) (D (tower n)) (D (tower n)) c :=
  let ⟨hT, hS⟩ := tower_total_sound n
  ⟨hT, hS, patch_accepts_diag _, first_incompleteness hT hS⟩

/-- Node count. -/
def size : Sexp → Nat | nil | atom _ => 1 | cons a d => size a + size d + 1

end Sexp
