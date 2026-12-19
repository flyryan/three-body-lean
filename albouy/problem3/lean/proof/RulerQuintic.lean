import RulerCentral

/-! The signed Euler quintic. Clearing the two nonzero directed gaps leaves a nonzero constant term for every sign choice. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


open Polynomial
def sign (b : Bool) : ℝ := if b then 1 else -1

lemma unit_sign (a : t≠0) : ∃ b, unitForce t=sign b/t^2 := by
  rcases lt_or_gt_of_ne a with h|h
  · refine ⟨false,?_⟩
    rw [unitForce,abs_of_neg h]
    simp only [sign,Bool.false_eq_true,↓reduceIte]
    field_simp
  refine ⟨true,?_⟩
  rw [unitForce,abs_of_pos h]
  simp only [sign,↓reduceIte]
  field_simp

def quintic (m : Data) (b c : Bool) : Polynomial ℝ :=
  (C m.m₁+C (m.m₁+m.m₂)*X)*X^2*(1+X)^2 -
  C (sign b)*(C (m.m₂+m.m₃)+C m.m₃*X)*(1+X)^2 +
  C (sign c)*(C m.m₃*X-C m.m₁)*X^2

lemma not_zero (m : Data) (b c) : quintic m b c≠0 := by
  intro e
  have a := congrArg (Polynomial.eval 0) e
  have l := (add_pos m.h₂ m.h₃).ne'
  cases b <;> simp [quintic,sign,l] at a
  linarith [m.h₂,m.h₃]

lemma central.quintic_root (d : central m t) : ∃ b c, (quintic m b c).IsRoot t := by
  obtain ⟨b,u⟩ := unit_sign d.1
  obtain ⟨c,v⟩ := unit_sign d.2.1
  refine ⟨b,c,?_⟩
  have e := d.2.2
  rw [rightForce,leftForce,u,v] at e
  have a := d.1
  have k := d.2.1
  rw [IsRoot]
  simp only [quintic,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_one]
  field_simp at e
  linear_combination e

theorem central_finite (m : Data) : Set.Finite {t | central m t} := by
  let U (b c : Bool) := {t | (quintic m b c).IsRoot t}
  have w (b c) : (U b c).Finite := finite_setOfPred_isRoot (not_zero m b c)
  apply ((w false false).union ((w false true).union
    ((w true false).union (w true true)))).subset
  intro s d
  obtain ⟨b,c,r⟩ := central.quintic_root d
  cases b <;> cases c
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr (Or.inl r))
  exact Or.inr (Or.inr (Or.inr r))

end
end Three.Ruler
