module

public import ThreeBody.ObliqueSquared
public import ThreeBody.ObliqueThirdDrive

/-! # Match four Kepler moments to the varying triangular torque -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def highDrive (lam M v U V W : ℝ) :=
  (-(15/2)*lam*M*v^2)*U + (-(15/8)*lam*(1+3*M^2)*v)*V +
  (-(15/16)*lam*M*(1+M^2))*W

lemma highDrive_eq (lam M v z : ℝ) :
    highDrive lam M v (z^3) (z^4) (z^5) = thirdDrive lam M v z := by
  unfold highDrive thirdDrive
  ring

def cubicRate (P : Track) (s lam M v t : ℝ) :=
  (P.g t * P.a t^2 * sineRatio P t -
    firstDrive P lam M (rate P s 2 t) (rate P s 3 t)) / P.ε^3 -
  highDrive lam M v (rate P s 3 t) (rate P s 4 t) (rate P s 5 t)

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B


lemma sine_clock (n : ℕ) :
    Tendsto (fun i => ((p i).a (x i)^(n+1) * sineRatio (p i) (x i) -
      rate (p i) s (n+1) (x i))/(p i).ε^2) L (𝓝 0) := by
  have h := ((B.a_lim.pow n).mul B.sin_sq).sub (B.rate_change_sq n)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with i
  rw [pow_succ]
  ring

lemma high_lim (v : ℝ) :
    Tendsto (fun i => highDrive lam M v (rate (p i) s 3 (x i)) (rate (p i) s 4 (x i))
      (rate (p i) s 5 (x i))) L (𝓝 (thirdDrive lam M v z)) := by
  rw [← highDrive_eq]
  exact (((B.moment 2).const_mul (-(15/2)*lam*M*v^2)).add
    ((B.moment 3).const_mul (-(15/8)*lam*(1+3*M^2)*v))).add
      ((B.moment 4).const_mul (-(15/16)*lam*M*(1+M^2)))

lemma cubic_match {v : ℝ} (G : Profiles L p lam M)
    (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v)) :
    Tendsto (fun i => cubicRate (p i) s lam M v (x i)) L (𝓝 0) := by
  have ht := (((B.third_ratio hv G).add ((hv.mul (B.sine_clock 1)).const_mul (3*lam))).add
    ((B.sine_clock 2).const_mul (3*lam*M/2))).sub (B.high_lim v)
  rw [mul_zero,mul_zero,add_zero,mul_zero,add_zero,sub_self] at ht
  apply ht.congr'
  filter_upwards [B.thin_pos] with i h
  simp only [cubicRate,firstDrive,show (1:ℕ)+1=2 by rfl,show (2:ℕ)+1=3 by rfl]
  field_simp
  ring

end Pin

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A


lemma cubic_match (G : Profiles L p lam M)
    (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v))
    {x : ι → ℝ} (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => cubicRate (p i) s lam M v (x i)) L (𝓝 0) := by
  apply A.by_angle
  intro l _ hl B
  apply B.by_pin (hx.filter_mono hl)
  intro l' _ _ _ _ hl' N
  exact N.cubic_match (G.restrict (hl'.trans hl)) (hv.mono_left (hl'.trans hl))

end Window

end ThreeBody.Release.Oblique
