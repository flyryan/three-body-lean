module

public import ThreeBody.SpatialWaitHead

/-! # Counting intervals in the separated regime, including the transition -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
def first (φ : ℝ → ℝ) (z h R : ℝ) := within φ (Tube.cut z h) R

lemma count_limit (hz : 0 < z) :
    Tendsto (fun h : ℝ => h*(Tube.cut z h:ℝ)) (𝓝[>] 0) (𝓝 z) := by
  have h := (cut_limit hz).sub hsmall
  rw [sub_zero] at h
  exact h.congr fun x => by ring

lemma count_scaled (hz : 0 < z) (c a : ℝ) :
    Tendsto (fun h : ℝ => 2*(c*(a*h)^3)*(Tube.cut z h:ℝ)/h^2)
      (𝓝[>] 0) (𝓝 (2*c*z*a^3)) := by
  have ht := (count_limit hz).const_mul (2*c*a^3)
  rw [show 2*c*a^3*z = 2*c*z*a^3 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  field_simp

lemma dilate_cut (ha : 0 < a) (h z : ℝ) :
    Tube.cut (a*z) (a*h) = Tube.cut z h := by
  unfold Tube.cut
  rw [mul_div_mul_left _ _ ha.ne']

lemma separate_small (g : Laws H c) (ha : 0 < a) (ha' : a < 1)
    (hz : 0 < z) (hu : z ≤ 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (Tube.head H (c*(a*h)^3) (Tube.cut z h)) =
      2*(c*(a*h)^3)*(Tube.cut z h:ℝ) := by
  have hl : a*z < 1 := (mul_le_of_le_one_right ha.le hu).trans_lt ha'
  have he := (Tube.dilation ha).eventually (eventual_left g (mul_pos ha hz) hl)
  filter_upwards [he,self_mem_nhdsWithin] with h hn hh
  have hp : 0 < h := hh
  have hc := g.positive
  rw [dilate_cut ha] at hn
  exact head_exact H (by positivity) hn

lemma nearby {u v : ℝ} (c z : ℝ) (hu : u < 2*c*z) (hv : 2*c*z < v) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ u < 2*c*z*a^3 ∧ 2*c*z*b^3 < v := by
  have ht := ((hsmall.const_sub 1).pow 3).const_mul (2*c*z)
  have hs := ((hsmall.const_add 1).pow 3).const_mul (2*c*z)
  simp only [sub_zero,add_zero,one_pow,mul_one] at ht hs
  obtain ⟨d,hd,h₁,h₂,h₃⟩ := ((ht.eventually (lt_mem_nhds hu)).and
    ((hs.eventually (gt_mem_nhds hv)).and
      ((hsmall.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin))).exists
  change 0 < d at h₃
  exact ⟨1-d,1+d,by linarith,by linarith,by linarith,hd,h₁⟩

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
