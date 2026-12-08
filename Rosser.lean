import Godel

/-!
# Computational Rosser theorem: consistency instead of soundness

A two-claim checker reads `(tag p x c)`: tag `0` claims `p ⬝ x ⇓ nil`, tag `1` claims
`p ⬝ x ⇓ t`. `Consistent` constrains only what `V` certifies; it says nothing about how `p ⬝ x`
actually evaluates. `R V` searches `c = 0, 1, …`, returning `t` on a certificate for `0` and `nil`
on one for `1`. A total, consistent, Σ₁-complete checker certifies neither claim about it.
-/

namespace Sexp

def Certifies (V tag p x : Sexp) (c : Nat) : Prop := ∃ v, (V ⬝ ⟪tag, p, x, num c⟫ ⇓ v) ∧ v ≠ nil
def Total2 (V : Sexp) : Prop := ∀ p x c, Halts V ⟪"0", p, x, num c⟫ ∧ Halts V ⟪"1", p, x, num c⟫
def Consistent (V : Sexp) : Prop := ∀ p x c₁ c₂, ¬ (Certifies V "0" p x c₁ ∧ Certifies V "1" p x c₂)
def Sigma1Complete (V : Sexp) : Prop := ∀ p x,
  ((p ⬝ x ⇓ nil) → ∃ c, Certifies V "0" p x c) ∧ ((p ⬝ x ⇓ "t") → ∃ c, Certifies V "1" p x c)
def Sound2 (V : Sexp) : Prop := ∀ p x c,
  (Certifies V "0" p x c → p ⬝ x ⇓ nil) ∧ (Certifies V "1" p x c → p ⬝ x ⇓ "t")

theorem sound2_consistent {V} (hS : Sound2 V) : Consistent V := fun p x _ _ ⟨h0, h1⟩ =>
  let ⟨_, hn⟩ := (hS p x _).1 h0; nomatch det hn ((hS p x _).2 h1)

/-- Certifies tag `0` and nothing else: consistent, yet it certifies `"t" ⬝ "t" ⇓ nil`. -/
theorem consistent_not_sound : ∃ V, Total2 V ∧ Consistent V ∧ ¬ Sound2 V :=
  ⟨⟪"eq", ⟪"car", "x"⟫, "0"⟫, fun _ _ _ => ⟨⟨_, 3, rfl⟩, ⟨_, 3, rfl⟩⟩,
    fun _ _ _ _ ⟨_, ⟨_, ⟨_, h⟩, v0⟩⟩ => v0 (det h ⟨3, rfl⟩),
    fun hS => let ⟨_, h⟩ := (hS "t" "t" 0).1 ⟨"t", ⟨3, rfl⟩, nofun⟩; nomatch det h ⟨1, rfl⟩⟩

/-- On `(self x . c)`: if `V` certifies `(0 x x c)` return `t`; else if it certifies `(1 x x c)`
return `nil`; else recurse on `(self x . c+1)`. -/
def rloop (V : Sexp) : Sexp :=
  ⟪"if", ⟪"run", ⟪"quote", V⟫, ask "0"⟫, "t",
    ⟪"if", ⟪"run", ⟪"quote", V⟫, ask "1"⟫, nil, ⟪"run", ⟪"car", "x"⟫, loop.next⟫⟫⟫
where ask (tag : Sexp) := ⟪"cons", tag, loop.ask⟫

def R (V : Sexp) : Sexp := ⟪"run", ⟪"quote", rloop V⟫, ⟪"cons", ⟪"quote", rloop V⟫, ⟪"cons", "x", nil⟫⟫⟫

section search
variable {V x : Sexp}

def rstate (V x : Sexp) (c : Nat) : Sexp := cons (rloop V) (cons x (num c))

theorem rask_runs {c} : ∀ {t : String}, (t = "0" ∨ t = "1") →
    rloop.ask t ⬝ rstate V x c ⇓ ⟪t, x, x, num c⟫
  | _, .inl rfl | _, .inr rfl => ⟨10, rfl⟩
theorem rinit_runs : ⟪"cons", ⟪"quote", rloop V⟫, ⟪"cons", "x", nil⟫⟫ ⬝ x ⇓ rstate V x 0 := ⟨4, rfl⟩

theorem rcar_runs {c} : ⟪"car", "x"⟫ ⬝ rstate V x c ⇓ rloop V := ⟨2, rfl⟩
theorem rnext_runs {c} : loop.next ⬝ rstate V x c ⇓ rstate V x (c + 1) := ⟨9, rfl⟩

theorem rif {c a b v r} {t : String} (h : V ⬝ ⟪t, x, x, num c⟫ ⇓ r)
    (hb : (if r = nil then b else a) ⬝ rstate V x c ⇓ v)
    (ht : t = "0" ∨ t = "1" := by decide) :
    ⟪"if", ⟪"run", ⟪"quote", V⟫, rloop.ask t⟫, a, b⟫ ⬝ rstate V x c ⇓ v :=
  runs_if (runs_run quote_runs (rask_runs ht) h) hb

theorem rif_inv {n c a b v} {t : String}
    (h : eval n ⟪"if", ⟪"run", ⟪"quote", V⟫, rloop.ask t⟫, a, b⟫ (rstate V x c) = some v)
    (ht : t = "0" ∨ t = "1" := by decide) :
    ∃ m r, m < n ∧ (V ⬝ ⟪t, x, x, num c⟫ ⇓ r) ∧
      eval m (if r = nil then b else a) (rstate V x c) = some v := by
  obtain ⟨m, r, hm, hr, h⟩ := if_inv h
  obtain ⟨_, _, _, _, hq, hw, hr⟩ := run_inv hr
  cases det hq quote_runs; cases det hw (rask_runs ht)
  exact ⟨m, r, hm, ⟨_, hr⟩, h⟩

/-- Whichever claim is certified first decides the answer; consistency rules out the other. -/
theorem rsearch (hT : Total2 V) (hC : Consistent V) : ∀ d c,
    (Certifies V "0" x x (c + d) → rloop V ⬝ rstate V x c ⇓ "t") ∧
    (Certifies V "1" x x (c + d) → rloop V ⬝ rstate V x c ⇓ nil)
  | d, c => by
    obtain ⟨⟨r0, h0⟩, ⟨r1, h1⟩⟩ := hT x x c
    by_cases z0 : r0 = nil
    · by_cases z1 : r1 = nil
      · cases d with
        | zero => exact ⟨fun ⟨_, ⟨_, ha⟩, a0⟩ => absurd ((det ha h0).trans z0) a0,
                         fun ⟨_, ⟨_, ha⟩, a0⟩ => absurd ((det ha h1).trans z1) a0⟩
        | succ d =>
          have ih := rsearch hT hC d (c + 1); rw [Nat.add_right_comm] at ih
          have go {w} (hw : rloop V ⬝ rstate V x (c + 1) ⇓ w) : rloop V ⬝ rstate V x c ⇓ w :=
            rif h0 (by simp only [z0, ↓reduceIte]; exact rif h1 (by
              simp only [z1, ↓reduceIte]; exact runs_run rcar_runs rnext_runs hw))
          exact ⟨fun h => go (ih.1 h), fun h => go (ih.2 h)⟩
      · exact ⟨fun h => absurd ⟨h, r1, h1, z1⟩ (hC _ _ _ _), fun _ => rif h0 (by
          simp only [z0, ↓reduceIte]; exact rif h1 (by simp only [z1, ↓reduceIte]; exact ⟨1, rfl⟩))⟩
    · exact ⟨fun _ => rif h0 (by simp only [z0, ↓reduceIte]; exact ⟨1, rfl⟩),
        fun h => absurd ⟨⟨r0, h0, z0⟩, h⟩ (hC _ _ _ _)⟩

theorem rsearch_exit : ∀ n c v, eval n (rloop V) (rstate V x c) = some v →
    (∃ c, Certifies V "0" x x c) ∨ (∃ c, Certifies V "1" x x c)
  | n+1, c, v, h => by
    obtain ⟨m, r, hm, hr, h⟩ := rif_inv h
    by_cases r0 : r = nil
    · simp only [r0, ↓reduceIte] at h
      obtain ⟨m', r', hm', hr', h⟩ := rif_inv h
      by_cases r1 : r' = nil
      · simp only [r1, ↓reduceIte] at h
        obtain ⟨_, _, _, _, hq, hw, h⟩ := run_inv h
        cases det hq rcar_runs; cases det hw rnext_runs
        exact rsearch_exit n (c + 1) v (eval_le (by omega) h)
      · exact .inr ⟨c, r', hr', r1⟩
    · exact .inl ⟨c, r, hr, r0⟩

end search

theorem rosser_halts_t {V} (hT : Total2 V) (hC : Consistent V) {c}
    (h0 : Certifies V "0" (R V) (R V) c) : R V ⬝ R V ⇓ "t" :=
  runs_run quote_runs rinit_runs ((rsearch hT hC c 0).1 (by rwa [Nat.zero_add]))

theorem rosser_halts_nil {V} (hT : Total2 V) (hC : Consistent V) {c}
    (h1 : Certifies V "1" (R V) (R V) c) : R V ⬝ R V ⇓ nil :=
  runs_run quote_runs rinit_runs ((rsearch hT hC c 0).2 (by rwa [Nat.zero_add]))

theorem rosser_sound_exit {V} (hH : Halts (R V) (R V)) :
    (∃ c, Certifies V "0" (R V) (R V) c) ∨ (∃ c, Certifies V "1" (R V) (R V) c) :=
  let ⟨v, n, h⟩ := hH
  let ⟨m, _, _, _, hq, hw, h⟩ := run_inv h
  by cases det hq quote_runs; cases det hw rinit_runs; exact rsearch_exit m 0 v h

/-- **Rosser's theorem.** A total, consistent, Σ₁-complete checker certifies neither claim about
`R V` on itself, and `R V` on itself never halts. No soundness is assumed. -/
theorem rosser_incompleteness {V} (hT : Total2 V) (hC : Consistent V) (hS1 : Sigma1Complete V) :
    (∀ c, ¬ Certifies V "0" (R V) (R V) c) ∧
    (∀ c, ¬ Certifies V "1" (R V) (R V) c) ∧
    ¬ Halts (R V) (R V) :=
  have n0 c (h : Certifies V "0" (R V) (R V) c) :=
    let ⟨_, h'⟩ := (hS1 _ _).2 (rosser_halts_t hT hC h); hC _ _ _ _ ⟨h, h'⟩
  have n1 c (h : Certifies V "1" (R V) (R V) c) :=
    let ⟨_, h'⟩ := (hS1 _ _).1 (rosser_halts_nil hT hC h); hC _ _ _ _ ⟨h', h⟩
  ⟨n0, n1, fun hH => (rosser_sound_exit hH).elim (fun ⟨c, h⟩ => n0 c h) (fun ⟨c, h⟩ => n1 c h)⟩

end Sexp
