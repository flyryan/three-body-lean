module

public import ThreeBody.ObliqueLimit

/-! # A Cauchy comparison clock for the singular time derivatives -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- Its derivative multiplied by the gap tends to s. -/
def virial (P : Track) (s t : ℝ) := 2*s*t - P.a t * P.u t

def weight (P : Track) (s t : ℝ) :=
  s + P.a t * drift P s t - P.ε^3 * P.f t * P.a t ^ 3

namespace Near
variable (N : Near P s lam K Tmax c)
include N

lemma virial_cont : ContinuousOn (virial P s) (Icc 0 P.T) :=
  (continuousOn_const.mul (continuousOn_id' _)).sub (N.ac.mul N.ordinary.1)

lemma virial_bound : |virial P s P.T| ≤ 2*s*Tmax+K := by
  have hh : |P.a P.T * P.u P.T| ≤ K := by
    apply le_of_tendsto (end_tendsto N.time (N.ac.mul N.ordinary.1).abs)
    filter_upwards [Ioo_mem_nhdsLT N.time] with x hx
    exact N.au_bound hx
  apply (abs_sub _ _).trans (add_le_add _ hh)
  have := N.strength
  have := N.time
  rw [abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left N.cap (by positivity)

lemma virial_deriv (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (virial P s) (weight P s t / P.a t) t := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  convert! ((hasDerivAt_id' t).const_mul (2*s)).sub
    ((N.da t ht).mul (N.du t ht)) using 1
  unfold weight drift
  field_simp
  ring

lemma compare {y dy : ℝ → ℝ} (hc : ContinuousOn y (Icc 0 P.T))
    (hd : ∀ t ∈ Ioo 0 P.T, HasDerivAt y (dy t) t) (hz : y 0 = 0) :
    ∃ t ∈ Ioo 0 P.T,
      y P.T * weight P s t = P.a t * dy t * virial P s P.T := by
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (virial P s) (fun z => weight P s z / P.a z) N.time N.virial_cont
    (fun _ ht => N.virial_deriv ht) y dy hc hd
  rw [hz,show virial P s 0 = 0 by simp [virial,N.rest],sub_zero,sub_zero,
    ← mul_div_assoc,div_eq_iff (N.gap _ (Ioo_subset_Ico_self hx)).ne'] at he
  exact ⟨x,hx,by linarith only [he]⟩

end Near
namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma weight_lim (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => weight (p i) s (x i)) L (𝓝 s) := by
  apply A.by_site hx
  intro l z r h B
  have hh := ((B.radius_lim.mul (B.drift_zero B.closed)).const_add s).sub
    ((B.force_zero B.interior).mul (B.radius_lim.pow 3))
  rw [mul_zero,zero_mul,add_zero,sub_zero] at hh
  exact hh

/-- If the derivative becomes negligible after multiplication by the gap,
the complete change on the moving time interval is negligible. -/
lemma weighted_test {y dy : ι → ℝ → ℝ}
    (hc : ∀ᶠ i in L, ContinuousOn (y i) (Icc 0 (p i).T) ∧
      (∀ t ∈ Ioo 0 (p i).T, HasDerivAt (y i) (dy i t) t) ∧ y i 0 = 0)
    (hd : ∀ w : ι → ℝ, (∀ᶠ i in L, w i ∈ Ioo 0 (p i).T) →
      Tendsto (fun i => (p i).a (w i) * dy i (w i)) L (𝓝 0)) :
    Tendsto (fun i => y i (p i).T) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, y i (p i).T * weight (p i) s t =
      (p i).a t * dy i t * virial (p i) s (p i).T := by
    filter_upwards [A.near,hc] with i N H
    exact N.compare H.1 H.2.1 H.2.2
  obtain ⟨w,hw,he⟩ := select_points hh
  have hz := (hd _ hw).zero_mul_isBoundedUnder_le (g := fun i => virial (p i) s (p i).T)
    (by
      refine ⟨2*s*Tmax+K,?_⟩
      change ∀ᶠ i in L, ‖virial (p i) s (p i).T‖ ≤ 2*s*Tmax+K
      filter_upwards [A.near] with i N
      exact (Real.norm_eq_abs _).trans_le N.virial_bound)
  have hu := A.weight_lim hw
  have hv := hz.div hu A.strength.ne'
  rw [zero_div] at hv
  apply hv.congr'
  filter_upwards [he,hu.eventually (lt_mem_nhds A.strength)] with i hi hp
  rw [Pi.div_apply,← hi,mul_div_cancel_right₀ _ (ne_of_gt hp)]

end Family

end ThreeBody.Release.Oblique
