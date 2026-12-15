module

public import ThreeBody.SpatialWaitDistribution

/-! # The observation time can be calibrated on the limiting orbit alone -/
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
variable {P L e : ℝ}

/-- The limiting period and the coefficient of t⁻⁴ on the tuned orbit
determine the entire time scale. The spin derivative cancels. -/
lemma cancel (g : Laws H c) (hp : 0 < P) (hl : 0 < L)
    (he : c = 2*√L/P^2/response H) :
    quadratic H*c^2 = L/P^4 := by
  have hs := slope_lower H g.smooth
  unfold quadratic
  rw [he]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hl.le]

/-- Pass count and physical deadline expressed using only the tuned motion. -/
def countScale (P L R : ℝ) := (L/(P^4*R))^((1:ℝ)/6)
def timeScale (P L R : ℝ) := (P^2*L/R)^((1:ℝ)/6)

lemma exponents {x : ℝ} (hx : 0 < x) :
    (x^6)^((1:ℝ)/6) = x := by
  rw [←Real.rpow_natCast_mul hx.le,show ((6:ℕ):ℝ)*((1:ℝ)/6) = 1 by norm_num,Real.rpow_one]

lemma count_formula (H : Curve φ) (hp : 0 < P) (hl : 0 < L) (hr : 0 < R)
    (he : quadratic H*c^2 = L/P^4) :
    z/stepSize H c R = z*countScale P L R := by
  unfold stepSize countScale
  rw [he,div_eq_mul_inv,←Real.inv_rpow (by positivity)]
  congr 2
  field_simp

lemma time_formula (H : Curve φ) (hp : 0 < P) (hl : 0 < L) (hr : 0 < R)
    (he : quadratic H*c^2 = L/P^4) :
    deadline H c P z R = z*timeScale P L R := by
  unfold deadline
  rw [count_formula H hp hl hr he,mul_assoc]
  congr 1
  unfold countScale timeScale
  have hh : P^2*L/R = P^6*(L/(P^4*R)) := by field_simp
  rw [hh,Real.mul_rpow (by positivity) (by positivity),exponents hp]

lemma clock_ratio (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun i : ℕ => F.date i/((i:ℝ)+1)) atTop (𝓝 P))
    (hp : 0 < P) (hl : 0 < L) (he : quadratic H*c^2 = L/P^4) (hz : 0 < z) :
    Tendsto (fun R : ℝ => observed φ (z*timeScale P L R) R) (𝓝[>] 0)
      (𝓝 (distribution z)) := by
  refine (time g F hf hp hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  rw [time_formula H hp hl hr he]

lemma count_ratio (g : Laws H c) (hp : 0 < P) (hl : 0 < L)
    (he : quadratic H*c^2 = L/P^4) (hz : 0 < z) :
    Tendsto (fun R : ℝ => share φ ⌊z*countScale P L R⌋₊ R) (𝓝[>] 0)
      (𝓝 (distribution z)) := by
  refine (condition g hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  unfold horizon Tube.cut
  rw [count_formula H hp hl hr he]

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space
