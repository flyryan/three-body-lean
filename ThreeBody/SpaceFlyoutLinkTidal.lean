module

public import ThreeBody.SpaceFlyoutLinkForce

/-! # Full mixed Lipschitz estimate for a Newtonian tidal force -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open Newton.Transport (variation curvature)
variable {u v₀ w₀ u' x' y' : E}

variable {n : E}

lemma node_change (hb : 0 < b) (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (hy : b+2 ≤ ⟪n,y⟫) (hy' : b+2 ≤ ⟪n,y'⟫) (ha : |a| ≤ 1) :
    ‖pull (node x y a) - pull (node x' y' a)‖ ≤
      2*(‖y-y'‖ + |a| * ‖x-x'‖)/b^3 := by
  refine (Newton.pull_lip hb (node_bound hn hx hy ha) (node_bound hn hx' hy' ha)).trans ?_
  have he : node x y a - node x' y' a = -(y-y') + a • (x-x') := by
    unfold node; module
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_add_le _ _).trans_eq (by rw [norm_neg,norm_smul,Real.norm_eq_abs])

lemma inner_change (hb : 0 < b) (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (hy : b+2 ≤ ⟪n,y⟫) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖combine a x y - combine a x' y‖ ≤ 2*‖x-x'‖/b^3 := by
  have hm := node_change (a:=a-1) hb hn hx hx' hy hy
    (abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2]))
  have hp := node_change (a:=a) hb hn hx hx' hy hy (by rw [abs_of_nonneg ha.1];exact ha.2)
  rw [sub_self,norm_zero,abs_of_nonpos (sub_nonpos.mpr ha.2)] at hm
  rw [sub_self,norm_zero,abs_of_nonneg ha.1] at hp
  unfold combine
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hm hp).trans_eq (by ring))

theorem mixed_change (hb : 0 < b) (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (hy : b+2 ≤ ⟪n,y⟫) (hy' : b+2 ≤ ⟪n,y'⟫) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖combine a x y - combine a x' y'‖ ≤
      2*‖x-x'‖/b^3 + 6*‖x'‖*‖y-y'‖/b^4 :=
  (norm_sub_le_norm_sub_add_norm_sub _ (combine a x' y) _).trans
    (add_le_add (inner_change hb hn hx hx' hy ha) (outer_change hb hn hx' hy hy' ha))

end Slow

end Shooting
end Tidal

end ThreeBody.Space
