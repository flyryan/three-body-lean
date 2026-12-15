module

public import ThreeBody.SpaceFlyoutSpectator

/-! # The radial acceleration bound without a lower bound on binary separation -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- Conservative acceleration estimate using both outer separations.
The bound is independent of the distance between B and C. -/
lemma force_le (hL : 0 ≤ L) (hp : 0 < gap M L (f t)) :
    ‖force M f t‖ ≤ Detection.gravity M / gap M L (f t)^2 := by
  have hm := Detection.positive_gravity M
  have hx : gap M L (f t) ≤ separation (f t) :=
    (le_add_of_nonneg_right hL).trans (gap_sep _ _ _)
  obtain ⟨hb,hc⟩ := le_min_iff.mp hx
  unfold Detection.gravity at hm
  rw [force,Flyout.offset_accel,norm_smul,Real.norm_of_nonneg hm.le,
    Detection.gravity,div_eq_mul_one_div (M.G*M.total)]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Flyout.left_pos M).le,
    Real.norm_of_nonneg (Flyout.right_pos M).le]
  have hq := add_le_add
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size hp hb) (Flyout.left_pos M).le)
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size hp hc) (Flyout.right_pos M).le)
  simpa only [←add_mul,Flyout.split M,one_mul,one_div] using hq

def distance (M : Masses) (L : ℝ) (f : ℝ → Triple3) (t : ℝ) := gap M L (f t)

def radialSpeed (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  Early.outward (jacobi M f t) (deriv (jacobi M f) t)

lemma Short.distances (h : Short M e L) (hp : 0 < distance M L f t) :
    0 < separation (f t) ∧ 0 < ‖jacobi M f t‖ := by
  constructor
  · exact (add_pos hp h.pos).trans_le (gap_sep M L (f t))
  exact (add_pos hp (mul_pos two_pos h.pos)).trans_le (gap_room M L (f t))

lemma Short.distance_deriv (h : Short M e L) (A : Flight M e D f) (ht : t ∈ D)
    (hp : 0 < distance M L f t) :
    HasDerivAt (distance M L f) (radialSpeed M f t) t := by
  obtain ⟨hs,hr⟩ := h.distances hp
  have hu := spectator_diff (A.laws t ht) hs
  exact ((Newton.Transport.length_deriv hu.hasDerivAt hr).sub_const (2*L)).congr_of_eventuallyEq
    (h.local_gap A ht hp)

def radialAccel (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  (‖deriv (jacobi M f) t‖^2 - radialSpeed M f t ^ 2)/‖jacobi M f t‖ +
    Early.outward (jacobi M f t) (force M f t)

lemma Short.speed_deriv (h : Short M e L) (A : Flight M e D f) (ht : t ∈ D)
    (hp : 0 < distance M L f t) :
    HasDerivAt (radialSpeed M f) (radialAccel M f t) t := by
  obtain ⟨hs,hr⟩ := h.distances hp
  have hu := (spectator_diff (A.laws t ht) hs).hasDerivAt
  have ha := spectator_law A ht hs
  have hh := (hu.inner ℝ ha).div (Newton.Transport.length_deriv hu hr) hr.ne'
  convert! hh using 1
  rw [radialAccel,real_inner_self_eq_norm_sq]
  unfold radialSpeed Early.outward
  field_simp
  ring

lemma Short.lower (h : Short M e L) (hp : 0 < distance M L f t) :
    -(Detection.gravity M/distance M L f t^2) ≤ radialAccel M f t := by
  have hr := (h.distances hp).2
  have ha := (abs_le.mp ((Early.projection _ _ hr).trans
    (force_le h.pos.le hp))).1
  have hb : radialSpeed M f t ^ 2 ≤ ‖deriv (jacobi M f) t‖^2 := by
    simpa only [radialSpeed,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (deriv (jacobi M f) t) hr) 2
  exact ha.trans (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) hr.le))

end Ejection
end Tidal

end ThreeBody.Space
