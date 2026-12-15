module

public import ThreeBody.SpaceFlyoutDichotomy

/-! # An all-energy comparison conditional only on an upper bound for the pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- Inner binding coefficient, with the reduced mass included. -/
def binding (M : Masses) := M.G*M.m₂*M.m₃

lemma binding_pos (M : Masses) : 0 < binding M :=
  mul_pos (mul_pos M.grav M.h₂) M.h₃

lemma total_weight (M : Masses) :
    outerMass M * Detection.gravity M + binding M = Ejection.weight M := by
  have hp := M.total_pos
  unfold outerMass Detection.gravity Ejection.weight binding
  field_simp
  ring

/-- Shifted outer distance measured from the fixed trial radius L. -/
def clearance (M : Masses) (L : ℝ) (f : ℝ → Triple3) (t : ℝ) := rho M f t - L

lemma below (M : Masses) (h : innerRadius P ≤ L) :
    outerRadius M P - L ≤ separation P :=
  by linarith only [h,(abs_le.mp (Ejection.near_pair M P)).1]

lemma pull_bound (hd : 0 < d) (hs : d ≤ separation (f t)) :
    ‖force M f t‖ ≤ Detection.gravity M/d^2 := by
  have hm := positive_gravity M
  obtain ⟨hb,hc⟩ := le_min_iff.mp hs
  unfold Detection.gravity at hm
  rw [Ejection.force,Flyout.offset_accel,norm_smul,Real.norm_of_nonneg hm.le,
    Detection.gravity,div_eq_mul_one_div (M.G*M.total)]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Flyout.left_pos M).le,
    Real.norm_of_nonneg (Flyout.right_pos M).le]
  have hq := add_le_add
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size hd hb) (Flyout.left_pos M).le)
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size hd hc) (Flyout.right_pos M).le)
  simpa only [←add_mul,Flyout.split M,one_mul,one_div] using hq

lemma outer_rate (H : Physical M e f t) (hs : 0 < separation (f t)) (hr : 0 < rho M f t) :
    HasDerivAt (rho M f) (radialSpeed M f t) t :=
  Newton.Transport.length_deriv (Ejection.spectator_diff H hs).hasDerivAt hr

lemma speed_rate (A : Flight M e D f) (ht : t ∈ D)
    (hs : 0 < separation (f t)) (hr : 0 < rho M f t) :
    HasDerivAt (radialSpeed M f) (radialAccel M f t) t := by
  have hu := (Ejection.spectator_diff (A.laws t ht) hs).hasDerivAt
  have ha := Ejection.spectator_law A ht hs
  have hx : 0 < ‖jacobi M f t‖ := hr
  have hh := (hu.inner ℝ ha).div (Newton.Transport.length_deriv hu hx) hx.ne'
  convert! hh using 1
  rw [Ejection.radialAccel,real_inner_self_eq_norm_sq]
  unfold Ejection.radialSpeed Early.outward
  field_simp
  ring

lemma lower (hd : 0 < d) (hs : d ≤ separation (f t)) (hr : 0 < rho M f t) :
    -(Detection.gravity M/d^2) ≤ radialAccel M f t := by
  have hx : 0 < ‖jacobi M f t‖ := hr
  have ha := (abs_le.mp ((Early.projection _ _ hx).trans (pull_bound (M := M) hd hs))).1
  have hb : radialSpeed M f t ^ 2 ≤ ‖deriv (jacobi M f) t‖^2 := by
    simpa only [Ejection.radialSpeed,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (deriv (jacobi M f) t) hx) 2
  exact ha.trans (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) hx.le))

lemma comparison {I : Set ℝ} (A : Flight M e D f)
    (hL : 0 < L) (hi : I ⊆ D) (hb : ∀ t ∈ I, innerRadius (f t) ≤ L) :
    Ejection.Law (Detection.gravity M) I (clearance M L f) (radialSpeed M f) where
  pos := positive_gravity M
  cont _ ht := ((Flyout.offset_cont M).continuousAt.comp
    (A.laws _ (hi ht)).cont).norm.sub continuousAt_const
  motion t ht hp := by
    have hv : clearance M L f t ≤ separation (f t) := below M (hb t ht)
    have hs := hp.trans_le hv
    have hr : 0 < rho M f t := hL.trans (sub_pos.mp hp)
    exact ⟨(outer_rate (A.laws _ (hi ht)) hs hr).sub_const L,_,speed_rate A (hi ht) hs hr,
      lower hp hv hr⟩

end BoundedPair
end Tidal

end ThreeBody.Space
