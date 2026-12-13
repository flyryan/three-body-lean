module

public import ThreeBody.ObliqueSample

/-! # The only possible limiting directions away from the binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def projection (s c d r h : ℝ) := r*(s*c)+h*(s*d)
def scale (s c d r h : ℝ) := (s+projection s c d r h)/(2*s)

namespace Site
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {z r h : ℝ}
variable (B : Site L p x s lam K Tmax c d z r h)
include B

lemma closed : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T :=
  B.interior.mono fun _ ht => Ioo_subset_Icc_self ht

lemma unit_circle : r^2+h^2=1 := by
  have := B.proper
  apply tendsto_nhds_unique_of_eventuallyEq ((B.cos_lim.pow 2).add (B.sin_lim.pow 2))
    tendsto_const_nhds
  filter_upwards [B.near,B.interior] with i N ht
  exact N.circle _ (Ioo_subset_Ico_self ht)

lemma radial_lim : Tendsto (fun i => radial (p i) s (x i)) L
    (𝓝 (projection s c d r h)) := by
  have hr := (B.cos_lim.mul (B.X_limit B.closed)).add (B.sin_lim.mul (B.Y_limit B.closed))
  refine hr.congr' ?_
  filter_upwards [B.near,B.interior] with i N ht
  exact (N.inverse_radial (Ioo_subset_Ico_self ht)).symm

lemma projection_pos : 0 < projection s c d r h :=
  add_pos_of_pos_of_nonneg
    (mul_pos ((half_pos B.angle.1).trans_le B.cosine.1) (mul_pos B.strength B.angle.1))
    (mul_nonneg B.positive.1 (mul_pos B.strength B.sine).le)

lemma scale_pos : 0 < scale s c d r h :=
  div_pos (add_pos B.strength B.projection_pos) (mul_pos two_pos B.strength)

lemma Q_lim : Tendsto (fun i => Q (p i) s (x i)) L (𝓝 (scale s c d r h)) := by
  have hh := (((B.radial_lim.const_add s).add
    (B.radius_lim.mul (B.drift_zero B.closed))).div_const (2*s))
  rw [mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [B.near,B.interior] with i N ht
  exact (N.Q_eq ht).symm

lemma projection_eq (hz : z ≠ 0) : projection s c d r h = s := by
  have := B.proper
  have hh := (((B.H_zero B.closed).pow 2).div B.radius_lim hz).const_sub s
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero] at hh
  exact tendsto_nhds_unique B.radial_lim hh

lemma angle_eq (hz : z ≠ 0) : r = c ∧ h = d := by
  have hdot : r*c+h*d=1 := by
    apply mul_left_cancel₀ B.strength.ne'
    have he := B.projection_eq hz
    unfold projection at he
    linarith only [he]
  have hzero : (r-c)^2+(h-d)^2=0 := by
    linear_combination B.unit_circle + B.circle - 2*hdot
  exact ⟨by nlinarith only [hzero,sq_nonneg (h-d)],
    by nlinarith only [hzero,sq_nonneg (r-c)]⟩

lemma bend_lim : Tendsto (fun i => bending (p i) s (x i)) L
    (𝓝 (projection s c d r h)) := by
  have ht := B.radial_lim.add ((B.force_zero B.interior).mul (B.radius_lim.pow 3))
  rw [zero_mul,add_zero] at ht
  exact ht

lemma g_lim : Tendsto (fun i => (p i).g (x i)) L (𝓝 (3 * lam * r)) := by
  simpa only [sub_add_cancel,zero_add] using
    (B.close_zero B.interior).add (B.cos_lim.const_mul (3*lam))

lemma drive_lim : Tendsto (fun i => drive (p i) (x i)) L (𝓝 (3*lam*c*d*z^2)) := by
  have hh := (B.g_lim.mul (B.radius_lim.pow 2)).mul B.sin_lim
  convert! hh using 2
  by_cases hz : z = 0
  · simp [hz]
  rw [(B.angle_eq hz).1,(B.angle_eq hz).2]
  ring

lemma rate_lim (n : ℕ) : Tendsto (fun i => rate (p i) s n (x i)) L
    (𝓝 (projection s c d r h * z^n / (s * scale s c d r h ^ (n+2)))) :=
  (B.bend_lim.mul (B.radius_lim.pow n)).div ((B.Q_lim.pow (n+2)).const_mul s)
    (mul_ne_zero B.strength.ne' (pow_ne_zero _ B.scale_pos.ne'))

lemma moment_lim {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun i => rate (p i) s n (x i)) L (𝓝 (z^n)) := by
  have hh := B.rate_lim n
  by_cases hz : z = 0
  · simpa only [hz,zero_pow hn,mul_zero,zero_div] using hh
  have hs := B.strength
  have hu : scale s c d r h = 1 := by
    unfold scale
    rw [B.projection_eq hz]
    field_simp
    ring
  rw [B.projection_eq hz,hu,one_pow,mul_one,mul_div_cancel_left₀ _ hs.ne'] at hh
  exact hh

end Site

end ThreeBody.Release.Oblique
