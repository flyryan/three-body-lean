module

public import ThreeBody.SpatialSignalIdentified

/-! # The direction of the collision ray when angular momentum vanishes -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}

/-- With zero total angular momentum, the spectator moves radially at a
binary encounter. Only the first system will need this hypothesis. -/
lemma Site.radial_equality (j : Site M e D f s) (H : MaximalFlight M P V D f)
    (hz : spinSquare M P V = 0) :
    ‖jacobi M f s‖^2 * ‖deriv (jacobi M f) s‖^2 =
      ⟪jacobi M f s,deriv (jacobi M f) s⟫^2 := by
  have hi := j.speed_id H
  rw [hz,add_zero,j.inertia,j.expansion,mul_pow] at hi
  apply mul_left_cancel₀ (pow_ne_zero 2 (outer_pos M).ne')
  exact (by linarith only [hi])

lemma radial_projection (hr : ‖x‖^2 * ‖y‖^2 = ⟪x,y⟫^2) (d : E) :
    ‖x‖^2 * ⟪y,d⟫ = ⟪x,y⟫ * ⟪x,d⟫ := by
  have he : ‖x‖^2 • y - ⟪x,y⟫ • x = 0 := by
    apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq]
    rw [real_inner_comm x y]
    linear_combination ‖x‖^2 * hr
  rw [←real_inner_smul_left,←real_inner_smul_left,sub_eq_zero.mp he]

lemma OuterGram.radial (ho : OuterGram x y A B)
    (hx : 0 < ‖x‖) (hr : ‖x‖^2 * ‖y‖^2 = ⟪x,y⟫^2)
    (hd : ‖d‖=‖w‖) (he : ⟪x,d⟫=⟪A,w⟫) : Gram x y d A B w := by
  refine ⟨ho.nx,ho.ny,hd,ho.xy,he,?_⟩
  have hr' := hr
  rw [ho.nx,ho.ny,ho.xy] at hr'
  apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
  rw [radial_projection hr,ho.nx,ho.xy,he,
    radial_projection hr']

theorem OuterGram.unoriented (ho : OuterGram x y A B)
    (hx : 0 < ‖x‖) (hr : ‖x‖^2 * ‖y‖^2 = ⟪x,y⟫^2)
    (hd : ‖d‖=‖w‖) (ha : aspect x d=aspect A w) :
    Gram x y d A B w ∨ Gram x y d A B (-w) := by
  unfold aspect at ha
  have hc := sub_left_inj.mp ha
  rw [←ho.nx] at hc
  have hp := mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
    ((div_left_inj₀ (pow_ne_zero 2 hx.ne')).mp hc)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with hh|hh
  · exact Or.inl (ho.radial hx hr hd hh)
  exact Or.inr (ho.radial hx hr (by rw [norm_neg,hd]) (by rw [inner_neg_right,hh]))

end ThreeBody.Space.Tidal.LongRange.Impact
