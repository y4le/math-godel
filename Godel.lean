/-!
# Gödel–Kleene first incompleteness for a pure Lisp

Programs are S-expressions, and so are their inputs. `eval n e x` runs `e` with fuel `n`, the
atom `x` naming the input; `none` means only that the fuel ran out. `run` executes code computed
as data, which is how the diagonal program `D V` searches every certificate inside the evaluator.
Init-only Lean: the axiom audit in `scripts/check.sh` finds only `propext` and `Quot.sound`.
-/

inductive Sexp | nil | atom (s : String) | cons (a d : Sexp)
  deriving DecidableEq

syntax "⟪" term,* "⟫" : term
macro_rules
  | `(⟪⟫) => `(Sexp.nil)
  | `(⟪$x⟫) => `(Sexp.cons $x Sexp.nil)
  | `(⟪$x, $xs,*⟫) => `(Sexp.cons $x ⟪$xs,*⟫)

namespace Sexp

def car : Sexp → Sexp | cons a _ => a | _ => nil
def cdr : Sexp → Sexp | cons _ d => d | _ => nil

/-- The input `x` and seven forms; `run p a` evaluates `p` to code and runs it on the value of `a`.
Anything else (other atoms, `nil`, malformed lists) evaluates to itself. -/
def eval : Nat → Sexp → Sexp → Option Sexp
  | 0, _, _ => none
  | n+1, e, x => match e with
    | atom "x" => some x
    | ⟪atom "quote", v⟫ => some v
    | ⟪atom "car", a⟫ => (eval n a x).map car
    | ⟪atom "cdr", a⟫ => (eval n a x).map cdr
    | ⟪atom "cons", a, b⟫ => do return cons (← eval n a x) (← eval n b x)
    | ⟪atom "eq", a, b⟫ => do return if (← eval n a x) = (← eval n b x) then atom "t" else nil
    | ⟪atom "if", c, a, b⟫ => do eval n (if (← eval n c x) = nil then b else a) x
    | ⟪atom "run", p, a⟫ => do eval n (← eval n p x) (← eval n a x)
    | e => some e

theorem eval_succ : ∀ {n e x v}, eval n e x = some v → eval (n+1) e x = some v
  | n+1, e, x, v, h => by
    have ih := @eval_succ n
    unfold eval at h ⊢
    split at h <;> simp_all [Option.bind_eq_some_iff] <;>
      repeat' first | exact h | exact ih h | (obtain ⟨a, h1, h⟩ := h; refine ⟨a, ih h1, ?_⟩)

theorem eval_le {n m e x v} (hnm : n ≤ m) (h : eval n e x = some v) : eval m e x = some v := by
  induction hnm with | refl => exact h | step _ ih => exact eval_succ ih

instance : Coe String Sexp := ⟨atom⟩

def num : Nat → Sexp | 0 => nil | c+1 => cons (atom "1") (num c)

/-- `p ⬝ x ⇓ v`: program `p` on input `x` returns `v`. -/
def Runs (p x v : Sexp) : Prop := ∃ n, eval n p x = some v
notation:50 p " ⬝ " x " ⇓ " v => Runs p x v

def Halts (p x : Sexp) : Prop := ∃ v, p ⬝ x ⇓ v
def Accepts (V p x : Sexp) (c : Nat) : Prop := ∃ v, (V ⬝ ⟪p, x, num c⟫ ⇓ v) ∧ v ≠ nil
def Total (V : Sexp) : Prop := ∀ p x c, Halts V ⟪p, x, num c⟫
def Sound (V : Sexp) : Prop := ∀ p x c, Accepts V p x c → ¬ Halts p x

/-- The search loop, run on `(self x . c)`: if `V` accepts `(x x c)` return `t`, else recurse on
`(self x . c+1)`. Recursion is self-application: `self` is the loop's own code. -/
def loop (V : Sexp) : Sexp := ⟪"if", ⟪"run", ⟪"quote", V⟫, ask⟫, "t", ⟪"run", ⟪"car", "x"⟫, next⟫⟫
where
  x' := ⟪"car", ⟪"cdr", "x"⟫⟫
  c' := ⟪"cdr", ⟪"cdr", "x"⟫⟫
  ask := ⟪"cons", x', ⟪"cons", x', ⟪"cons", c', nil⟫⟫⟫
  next := ⟪"cons", ⟪"car", "x"⟫, ⟪"cons", x', ⟪"cons", "1", c'⟫⟫⟫

/-- The diagonal program: on input `x`, search for a certificate that `x` never halts on `x`.
For a total checker, `D V` tries certificates in order until one is accepted. -/
def D (V : Sexp) : Sexp := ⟪"run", ⟪"quote", loop V⟫, ⟪"cons", ⟪"quote", loop V⟫, ⟪"cons", "x", nil⟫⟫⟫

theorem det {n e x v w} (h : eval n e x = some v) : (e ⬝ x ⇓ w) → v = w
  | ⟨m, h'⟩ => (Nat.le_total n m).elim
    (fun le => Option.some.inj ((eval_le le h).symm.trans h'))
    (fun le => Option.some.inj (h.symm.trans (eval_le le h')))

theorem run_inv : ∀ {n p a x v}, eval n ⟪"run", p, a⟫ x = some v →
    ∃ m q w, m < n ∧ eval m p x = some q ∧ eval m a x = some w ∧ eval m q w = some v
  | m+1, _, _, _, _, h => by
    simp [eval, Option.bind_eq_some_iff] at h; exact let ⟨q, hq, w, hw, h⟩ := h; ⟨m, q, w, by omega, hq, hw, h⟩

theorem if_inv : ∀ {n c a b x v}, eval n ⟪"if", c, a, b⟫ x = some v →
    ∃ m r, m < n ∧ eval m c x = some r ∧ eval m (if r = nil then b else a) x = some v
  | m+1, _, _, _, _, _, h => by
    simp [eval, Option.bind_eq_some_iff] at h; exact let ⟨r, hr, h⟩ := h; ⟨m, r, by omega, hr, h⟩

theorem runs_run {p a x q w v} : (p ⬝ x ⇓ q) → (a ⬝ x ⇓ w) → (q ⬝ w ⇓ v) → ⟪"run", p, a⟫ ⬝ x ⇓ v
  | ⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩ => ⟨i + j + k + 1, by
    simp [eval, eval_le (by omega : i ≤ i + j + k) hi, eval_le (by omega : j ≤ i + j + k) hj,
      eval_le (by omega : k ≤ i + j + k) hk]⟩

theorem runs_if {c a b x r v} :
    (c ⬝ x ⇓ r) → ((if r = nil then b else a) ⬝ x ⇓ v) → ⟪"if", c, a, b⟫ ⬝ x ⇓ v
  | ⟨i, hi⟩, ⟨j, hj⟩ => ⟨i + j + 1, by
    simp [eval, eval_le (by omega : i ≤ i + j) hi, eval_le (by omega : j ≤ i + j) hj]⟩

section search
variable {V x : Sexp}

def state (V x : Sexp) (c : Nat) : Sexp := cons (loop V) (cons x (num c))

theorem ask_runs {c} : loop.ask ⬝ state V x c ⇓ ⟪x, x, num c⟫ := ⟨9, rfl⟩
theorem next_runs {c} : loop.next ⬝ state V x c ⇓ state V x (c+1) := ⟨9, rfl⟩
theorem quote_runs {v x} : ⟪"quote", v⟫ ⬝ x ⇓ v := ⟨1, rfl⟩
theorem car_runs {c} : ⟪"car", "x"⟫ ⬝ state V x c ⇓ loop V := ⟨2, rfl⟩

theorem search_sound : ∀ n c v, eval n (loop V) (state V x c) = some v → ∃ c', Accepts V x x c'
  | n+1, c, v, h => by
    obtain ⟨m, r, hm, hr, h⟩ := if_inv h
    obtain ⟨_, _, w, _, hq, hw, hr⟩ := run_inv hr
    cases det hq ⟨1, rfl⟩; cases det hw ask_runs
    by_cases r0 : r = nil
    · simp only [r0, ↓reduceIte] at h
      obtain ⟨_, _, w, _, hq, hw, h⟩ := run_inv h
      cases det hq car_runs; cases det hw next_runs
      exact search_sound n (c+1) v (eval_le (by omega) h)
    · exact ⟨c, r, ⟨_, hr⟩, r0⟩

theorem search_complete (hT : Total V) : ∀ d c, Accepts V x x (c + d) → Halts (loop V) (state V x c)
  | d, c, ⟨a, ⟨_, ha⟩, a0⟩ => by
    obtain ⟨r, hr⟩ := hT x x c
    have hc := runs_run quote_runs (ask_runs (V := V)) hr
    by_cases r0 : r = nil
    · cases d with
      | zero => exact absurd ((det ha hr).trans r0) a0
      | succ d =>
        obtain ⟨v, hv⟩ := search_complete hT d (c + 1) (by rw [Nat.add_right_comm]; exact ⟨a, ⟨_, ha⟩, a0⟩)
        exact ⟨v, runs_if hc (by simp only [r0, ↓reduceIte]; exact runs_run car_runs next_runs hv)⟩
    · exact ⟨"t", runs_if hc (by simp only [r0, ↓reduceIte]; exact ⟨1, rfl⟩)⟩

theorem halts_D (hT : Total V) : Halts (D V) x ↔ ∃ c, Accepts V x x c := by
  constructor
  · intro ⟨v, n, h⟩
    obtain ⟨m, _, w, _, hq, hw, h⟩ := run_inv h
    cases det hq quote_runs; cases det hw (⟨4, rfl⟩ : _ ⬝ x ⇓ state V x 0)
    exact search_sound m 0 v h
  · intro ⟨c, hc⟩
    obtain ⟨v, hv⟩ := search_complete hT c 0 (by rwa [Nat.zero_add])
    exact ⟨v, runs_run quote_runs ⟨4, rfl⟩ hv⟩

end search

/-- **Diagonal lemma, from `eval` alone.** `D V` halts on itself iff `V` certifies that it doesn't. -/
theorem diagonal {V} (hT : Total V) : Halts (D V) (D V) ↔ ∃ c, Accepts V (D V) (D V) c := halts_D hT

/-- **Gödel–Kleene first incompleteness.** A total, sound checker misses a true non-halting fact. -/
theorem first_incompleteness {V} (hT : Total V) (hS : Sound V) :
    ¬ Halts (D V) (D V) ∧ ∀ c, ¬ Accepts V (D V) (D V) c :=
  have hA c (hc : Accepts V (D V) (D V) c) := hS _ _ _ hc ((diagonal hT).2 ⟨c, hc⟩)
  ⟨fun h => let ⟨c, hc⟩ := (diagonal hT).1 h; hA c hc, hA⟩

/-- `H` decides halting: on `(p x)` it returns a non-`nil` value exactly when `p` halts on `x`. -/
def Decides (H : Sexp) : Prop := ∀ p x, ∃ v, (H ⬝ ⟪p, x⟫ ⇓ v) ∧ (v ≠ nil ↔ Halts p x)

/-- The checker "`H` says no": accepts `(p, x, c)` iff `H` answers `nil` on `(p, x)`. -/
def negate (H : Sexp) : Sexp :=
  ⟪"if", ⟪"run", ⟪"quote", H⟫, ⟪"cons", ⟪"car", "x"⟫, ⟪"cons", ⟪"car", ⟪"cdr", "x"⟫⟫, nil⟫⟫⟫, nil, "t"⟫

theorem negate_runs {H p x r c} (h : H ⬝ ⟪p, x⟫ ⇓ r) : negate H ⬝ ⟪p, x, num c⟫ ⇓ if r = nil then "t" else nil :=
  runs_if (runs_run quote_runs ⟨6, rfl⟩ h) (by by_cases r0 : r = nil <;> simp [r0] <;> exact ⟨1, rfl⟩)

/-- **Halting is undecidable**, as a corollary: a decider would make `negate H` complete. -/
theorem no_halting_decider (H : Sexp) : ¬ Decides H := fun hH => by
  have hS : Sound (negate H) := fun p x c ⟨a, ha, a0⟩ hp => by
    obtain ⟨r, hr, hd⟩ := hH p x
    obtain ⟨_, h⟩ := ha; cases det h (negate_runs (c := c) hr)
    by_cases r0 : r = nil <;> simp_all
  have hT : Total (negate H) := fun p x c => let ⟨_, hr, _⟩ := hH p x; ⟨_, negate_runs hr⟩
  obtain ⟨hn, hA⟩ := first_incompleteness hT hS
  obtain ⟨r, hr, hd⟩ := hH (D (negate H)) (D (negate H))
  by_cases r0 : r = nil
  · exact hA 0 ⟨_, negate_runs hr, by simp [r0]⟩
  · exact hn (hd.1 r0)

end Sexp
