module

public import ThreeBody.ObliquePin

/-! # A first-order match of the full angular drive by two Kepler moments -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def quadRate (P : Track) (lam : ℝ) := 3*lam*P.C 0
def octRate (P : Track) (lam M : ℝ) := 3*lam*M/2 * (1-5*P.C 0^2)

def torqueError (P : Track) (s lam M t : ℝ) :=
  (P.g t * P.a t ^ 2 * sineRatio P t -
    (quadRate P lam * rate P s 2 t + P.ε * octRate P lam M * rate P s 3 t)) / P.ε

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B

lemma g_remainder :
    Tendsto (fun i => ((p i).g (x i) - 3*lam*(p i).C (x i) -
      3*lam*M/2 * (1 - 5*(p i).C (x i)^2) * (p i).a (x i) * (p i).ε) / (p i).ε)
      L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [B.band,B.interior,B.expansion _ (half_pos hδ)] with i N hx ha
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos N.small]
  exact ((div_le_iff₀ N.small).mpr (ha _ hx)).trans_lt (half_lt_self hδ)


lemma second_match :
    Tendsto (fun i => ((p i).C (x i) * (p i).a (x i)^2 * sineRatio (p i) (x i) -
      (p i).C 0 * rate (p i) s 2 (x i))/(p i).ε) L (𝓝 0) := by
  have ht := (B.a_lim.mul ((B.cos_err.mul B.ratio_lim).add
    (B.initial.mul B.sin_err))).sub (B.initial.mul (B.rate_change 1))
  rw [zero_mul,mul_zero,zero_add,mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards with i
  norm_num
  ring

lemma third_match :
    Tendsto (fun i => (1-5*(p i).C (x i)^2) * (p i).a (x i)^3 * sineRatio (p i) (x i) -
      (1-5*(p i).C 0^2) * rate (p i) s 3 (x i)) L (𝓝 0) := by
  have h₁ := ((((B.c_lim.pow 2).const_mul 5).const_sub 1).mul (B.a_lim.pow 3)).mul B.ratio_lim
  have h₂ := (((B.initial.pow 2).const_mul 5).const_sub 1).mul (B.moment 2)
  have hh := h₁.sub h₂
  have he : (1-5*r^2)*z^3*h - (1-5*c^2)*z^3 = 0 := by
    by_cases hz : z = 0
    · simp [hz]
    rw [(B.at_positive hz).1,(B.at_positive hz).2.1,mul_one,sub_self]
  rw [show 2+1 = (3:ℕ) by rfl,he] at hh
  exact hh

lemma torque_match :
    Tendsto (fun i => torqueError (p i) s lam M (x i)) L (𝓝 0) := by
  have ht := (((B.g_remainder.mul (B.a_lim.pow 2)).mul B.ratio_lim).add
    (B.second_match.const_mul (3*lam))).add (B.third_match.const_mul (3*lam*M/2))
  simp only [zero_mul,mul_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [B.thin_pos] with i he
  unfold torqueError quadRate octRate
  field_simp
  ring

end Pin

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma torque_match {x : ι → ℝ} (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => torqueError (p i) s lam M (x i)) L (𝓝 0) := by
  apply A.by_angle
  intro l _ hl B
  apply B.by_pin (hx.filter_mono hl)
  exact fun _ _ _ _ _ _ N => N.torque_match

end Window

end ThreeBody.Release.Oblique
