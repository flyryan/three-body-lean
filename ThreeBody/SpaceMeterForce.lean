module

public import ThreeBody.SpaceMeterSlots

/-! # The pairing in compactified variables and its root-speed consequence -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

lemma pairing (H : Valid M e p) (t : ℝ) (i : Fin 3) :
    let v := pack p t
    ⟪momentum i v,root i (sphereField M e v)⟫ - ⟪root i v,momentum i (sphereField M e v)⟫ =
      2*barrier v*v.2.2^2*coeff M i*edge (i+1) v*edge (i+2) v +
        2*v.2.2*⟪Q (root i v),numerator M e v.2.2 v.1⟫ := by
  dsimp only
  rw [root_rate,momentum_rate,sphere_pair,slot_pair H t i,barrier]
  ring

lemma balance_bound {u w X Y : U} {h : ℝ} {d : E}
    (he : ⟪w,X⟫ - ⟪u,Y⟫ = a + 2*h*⟪Q u,d⟫)
    (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hY : ‖Y‖ ≤ 51*P) (hn : ‖d‖ ≤ 3*P) :
    a ≤ ‖X‖ + 57*P*‖u‖ := by
  have h₁ : ⟪w,X⟫ ≤ ‖X‖ :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hw)
  have h₂ : -⟪u,Y⟫ ≤ ‖u‖*(51*P) :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  have h₃ : 2*h*(-⟪Q u,d⟫) ≤ 2*(‖u‖*(3*P)) := by
    have hz : ‖Q u‖ ≤ ‖u‖ := by
      rw [Q_norm,pow_two]
      exact mul_le_of_le_one_right (norm_nonneg _) hu
    have h' := ((neg_le_abs _).trans (abs_real_inner_le_norm (Q u) d)).trans
      (mul_le_mul hz hn (norm_nonneg _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*h)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hh'] : 2*h ≤ 2)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hn)))
  linarith only [he,h₁,h₂,h₃]

lemma packed_balance (H : Valid M e p) (t : ℝ) (i : Fin 3) :
    let v := pack p t
    2*barrier v*v.2.2^2*coeff M i*edge (i+1) v*edge (i+2) v ≤
      ‖root i (sphereField M e v)‖ + 57*fieldWeight M e*‖root i v‖ :=
  balance_bound (pairing H t i)
    ((root_le _ _).trans (pack_norm p t)) ((momentum_le _ _).trans (pack_norm p t))
    (height_pos p t) (height_le p t)
    ((momentum_le _ _).trans (field_bound M e (pack_norm p t)))
    (norm_major (budget_shift M e) (pack_norm p t))

end Meter

end ThreeBody.Space
