module

public import ThreeBody.ObliqueCubicImpulse

/-! # The cubic location of any actual binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

variable {w : ℝ}

lemma offset_slope (hw : Tendsto (fun i => offset (p i) M) L (𝓝 w)) :
    Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 (-(7*M/16))) := by
  have h := (hw.mul (A.thin.pow 2)).sub_const (7*M/16)
  norm_num only [zero_pow,mul_zero,zero_sub,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at h
  apply h.congr'
  filter_upwards [A.thin_pos] with i hp
  unfold offset
  field_simp
  ring

/-- Necessary for any binary in the family. It is a sharper exclusion test,
not an assertion that truncating a series produces an exact collision. -/
theorem cubic_binary (G : Profiles L p lam M)
    (hb : ∀ᶠ i in L, (p i).a (p i).T = 0) :
    Tendsto (fun i => offset (p i) M) L (𝓝 (location M)) := by
  have hs := A.strength
  have hl := A.grav
  have hi : 0 < 3*lam*√(2/s)*(5*π/32) := by positivity
  have hv := A.binary_limit hb
  rw [show -7*M/16 = -(7*M/16) by ring] at hv
  have hh := (A.cubic_impulse G hv).neg.div_const (3*lam*√(2/s)*(5*π/32))
  rw [correction_center,mul_neg,neg_neg,mul_div_cancel_left₀ _ hi.ne'] at hh
  apply hh.congr'
  filter_upwards [hb,A.thin_pos] with i h hp
  have hz : torque (p i) = 0 := by simp [torque,endpointSpin,h]
  rw [hz,zero_sub,offset]
  field_simp

lemma twelfth_spin (G : Profiles L p lam M)
    (hw : Tendsto (fun i => offset (p i) M) L (𝓝 w)) :
    Tendsto (fun i => endpointSpin (p i)/(p i).ε^6) L
      (𝓝 (3*lam*√(2/s)*(5*π/32) * (w - location M))) := by
  have hv := A.offset_slope hw
  have hh := ((A.cubic_impulse G hv).add (hw.const_mul
    (3*lam*√(2/s)*(5*π/32)))).mul (A.layer le_rfl hv).sin_one
  rw [correction_center,mul_one,← mul_add,neg_add_eq_sub] at hh
  apply hh.congr'
  filter_upwards [A.stable] with i N
  have hp := N.small
  have hs := N.sine0
  unfold torque offset
  field_simp
  ring

end Window

end ThreeBody.Release.Oblique
