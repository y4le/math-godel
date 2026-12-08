import Godel

namespace Sexp

/-- Lisp-style printing: `(a b . c)`, with `()` for `nil`. -/
def toStr : Sexp → String
  | nil => "()"
  | atom s => s
  | cons a d => "(" ++ toStr a ++ rest d
where rest : Sexp → String
  | nil => ")"
  | cons a d => " " ++ toStr a ++ rest d
  | atom s => " . " ++ s ++ ")"

instance : ToString Sexp := ⟨toStr⟩
instance : Repr Sexp := ⟨fun e _ => toStr e⟩

/-- `(run x x)`: run your input on itself. On itself, it calls itself forever. -/
def loop0 : Sexp := ⟪"run", "x", "x"⟫

theorem loop0_diverges : ∀ n, eval n loop0 loop0 = none
  | 0 | 1 => rfl
  | n+2 => loop0_diverges (n+1)

/-- Accepts `(p, x, c)` iff `p` and `x` are both `loop0`; the certificate is ignored. -/
def demoV : Sexp :=
  ⟪"if", ⟪"eq", ⟪"car", "x"⟫, ⟪"quote", loop0⟫⟫, ⟪"eq", ⟪"car", ⟪"cdr", "x"⟫⟫, ⟪"quote", loop0⟫⟫, nil⟫

theorem runs_eq {a b x u w} : (a ⬝ x ⇓ u) → (b ⬝ x ⇓ w) → ⟪"eq", a, b⟫ ⬝ x ⇓ if u = w then "t" else nil
  | ⟨i, hi⟩, ⟨j, hj⟩ => ⟨i + j + 1, by
    simp [eval, eval_le (by omega : i ≤ i + j) hi, eval_le (by omega : j ≤ i + j) hj]⟩

theorem demoV_runs (p x c) : demoV ⬝ ⟪p, x, num c⟫ ⇓ if p = loop0 ∧ x = loop0 then "t" else nil :=
  runs_if (runs_eq ⟨2, rfl⟩ quote_runs) <| by
    by_cases hp : p = loop0 <;> simp [car, hp]
    · exact runs_eq ⟨3, rfl⟩ quote_runs
    · exact ⟨1, rfl⟩

theorem demoV_total : Total demoV := fun p x c => ⟨_, demoV_runs p x c⟩

theorem demoV_sound : Sound demoV := fun p x c ⟨v, h, v0⟩ ⟨_, n, hn⟩ => by
  obtain ⟨_, h⟩ := h
  cases det h (demoV_runs p x c)
  by_cases hp : p = loop0 <;> by_cases hx : x = loop0 <;> simp_all [loop0_diverges]

theorem demoV_accepts_loop0 : Accepts demoV loop0 loop0 0 := ⟨"t", ⟨5, rfl⟩, nofun⟩

theorem demoV_incompleteness :
    ¬ Halts (D demoV) (D demoV) ∧ ∀ c, ¬ Accepts demoV (D demoV) (D demoV) c :=
  first_incompleteness demoV_total demoV_sound

/-- Replays the search of `D V` on input `x`, for at most `k` certificates, with a fresh `fuel`
budget per query. At certificate `c` the loop evaluates its own test `(run (quote V) ask)` on its
state `(self x . c)`; the search stops at the first answer other than `()`. Returns each `c` with
the checker's answer. -/
def trace (V x : Sexp) (k : Nat) (fuel : Nat := 1000) : List (Nat × Option Sexp) := go 0 k
where go (c : Nat) : Nat → List (Nat × Option Sexp)
  | 0 => []
  | k+1 =>
    let r := eval fuel ⟪"run", ⟪"quote", V⟫, loop.ask⟫ (state V x c)
    (c, r) :: if r = some nil then go (c+1) k else []

end Sexp
