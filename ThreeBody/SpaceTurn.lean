module

public import ThreeBody.SpaceImpact

/-! # The circle action on one spatial edge -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

structure Turn where
  a : ℝ
  b : ℝ
  unit : a^2 + b^2 = 1

abbrev Turns := Bodies Turn

def turn (g : Turn) : U →L[ℝ] U :=
  g.a • ContinuousLinearMap.id ℝ U + g.b • Jmap

lemma turn_apply (g : Turn) (u : U) : turn g u = g.a • u + g.b • J u := rfl

lemma J_twice (u : U) : J (J u) = -u := by
  ext i
  fin_cases i <;> simp [J]

lemma J_preserves (u v : U) : ⟪J u,J v⟫ = ⟪u,v⟫ := by
  rw [J_skew,J_twice,inner_neg_left,neg_neg,real_inner_comm]

lemma J_Lt (u : U) (x : E) : Lt (J u) x = J (Lt u x) := by
  ext i
  fin_cases i <;> simp [Lt,J] <;> ring

lemma J_mixed (u v : U) : L (J u) v = -L u (J v) := by
  rw [L_comm,J_swap]

lemma J_invariant (u v : U) : L (J u) (J v) = L u v := by
  rw [J_mixed,J_twice,show L u (-v) = -L u v from map_neg (Lmap u) v,neg_neg]

lemma turn_J (g : Turn) (u : U) : J (turn g u) = turn g (J u) := by
  change Jmap (turn g u) = _
  rw [turn_apply,map_add,map_smul,map_smul]
  rfl

lemma turn_inner (g : Turn) (u v : U) : ⟪turn g u,turn g v⟫ = ⟪u,v⟫ := by
  simp only [turn_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,J_preserves]
  rw [real_inner_comm (J v) u,J_skew u v]
  linear_combination ⟪u,v⟫ * g.unit

lemma turn_norm (g : Turn) (u : U) : ‖turn g u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,turn_inner,real_inner_self_eq_norm_sq]

lemma turn_L (g : Turn) (u v : U) : L (turn g u) (turn g v) = L u v := by
  simp only [turn_apply,L_add,L_add_right,L_smul,L_smul_right,J_invariant]
  rw [J_mixed]
  calc
    _ = (g.a^2 + g.b^2) • L u v := by module
    _ = _ := by rw [g.unit,one_smul]

lemma turn_Lt (g : Turn) (u : U) (x : E) : Lt (turn g u) x = turn g (Lt u x) := by
  rw [turn_apply,Lt_add,Lt_smul,Lt_smul,J_Lt,turn_apply]

lemma turn_B (g : Turn) (u w : U) : B (turn g u) (turn g w) = B u w := by
  rw [B,B,turn_L]

lemma turn_P (g : Turn) (u w : U) : P (turn g u) (turn g w) = P u w := by
  rw [P,P,turn_norm,turn_B]

lemma turn_Q (g : Turn) (u : U) : Q (turn g u) = Q u := turn_L g u u

end ThreeBody.Space
