module

public import Ephem.Estimate

/-! Keep the launch speed allowance, but start the energy integral at an
arbitrary later time. This gives an explicit error against a *single*
frequency on the whole ray. -/
@[expose] public noncomputable section
namespace Ephem
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Space.Tidal.Scattering ThreeBody.Release
variable {M : Masses} {Q V : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {B : Bounds M} {U J A l h n γ s t T : ℝ}

lemma Cost.between (g : Cost B (f T) (deriv f T) U J)
    (a : B.Arc f T t) (hs : s ∈ Icc T t) :
    |specific M (f t) (deriv f t) - specific M (f s) (deriv f s)| ≤
      2*J/B.gap (f s)^3 := by
  let H r := corrected M (f r) (deriv f r)
  let R r := J/B.gap (f r)^3
  have drift : |H t-H s| ≤ R s-R t := by
    rw [← Real.norm_eq_abs]
    apply displacement (m:=H) (g₀:=R) hs.2
    intro r hr
    have i : r ∈ Icc T t := ⟨hs.1.trans hr.1,hr.2⟩
    obtain ⟨d,hd,k⟩ := decrement (i:=3) (by decide) (a.restrict i) g.reserve.le
    norm_num at k
    exact ⟨_,_,corrected_rate (a.zone r i) (a.velocity r i) (a.force r i),
      hd,(g.slope (a.restrict i)).trans k⟩
  have close (r) (i : r ∈ Icc T t) :
      |specific M (f r) (deriv f r)-H r| ≤ R r := by
    have b := a.zone r i
    have u := mul_pos M.grav M.h₁
    unfold H R
    rw [corrected,sub_sub_cancel,abs_mul,abs_of_pos u]
    apply (mul_le_mul_of_nonneg_left (potential_le b) u.le).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right g.enough (pow_nonneg b.outer.le _)
  rw [mul_div_assoc]
  change _ ≤ 2*R s
  have x := abs_le.mp (close t (right_mem_Icc.mpr a.time))
  have y := abs_le.mp (close s hs)
  have z := abs_le.mp drift
  exact abs_le.mpr (by constructor <;> linarith only [x.1,x.2,y.1,y.2,z.1,z.2])

private lemma cubes {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a : x ≤ A) (b : y ≤ A) :
    |x^3-y^3| ≤ 2*A*|x^2-y^2| := by
  rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring,
    show x^2-y^2=(x-y)*(x+y) by ring,abs_mul,abs_mul,
    abs_of_pos (show 0 < x^2+x*y+y^2 by positivity),
    abs_of_pos (add_pos hx hy),mul_left_comm (2*A)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right a hx.le,mul_le_mul_of_nonneg_right b hy.le,
    mul_le_mul_of_nonneg_right a hy.le,mul_le_mul_of_nonneg_right b hx.le,mul_pos hx hy]

def clockFee (M : Masses) (A J : ℝ) := 8*A*J/gm M

theorem Settings.common (g : Settings B (f T) (deriv f T) U J l h A n γ)
    (H : MaximalFlight M Q V D f) (hT : T ∈ D) :
    ∃ ν > 0, |ν-n| ≤ γ ∧ Tendsto (Scattering.clock M f) atTop (𝓝 ν) ∧
      ∀ s ≥ T, |Scattering.clock M f s-ν| ≤ clockFee M A J/B.gap (f s)^3 := by
  let dep : Departure M f := ⟨B,D,T,g.initial.future hT H⟩
  obtain ⟨K,hK,_,w⟩ := dep.frequencies
  have lim := w.limit (by decide)
  have k := gm_pos M
  refine ⟨_,div_pos (pow_pos hK 3) k,?_,lim,?_⟩
  · apply le_of_tendsto (lim.sub_const n).abs
    filter_upwards [eventually_ge_atTop T] with t ht
    have a := extend H hT g.initial ht
    exact (calibrated a g.price g.low g.high g.peak g.bound g.forward g.slow
      g.fast).mean t (right_mem_Icc.mpr ht)
  intro s hs
  rw [abs_sub_comm]
  apply le_of_tendsto (lim.sub_const (Scattering.clock M f s)).abs
  filter_upwards [eventually_ge_atTop s] with t ht
  have a := extend H hT g.initial (hs.trans ht)
  have i : s ∈ Icc T t := ⟨hs,ht⟩
  have r := calibrated a g.price g.low g.high g.peak g.bound g.forward g.slow g.fast
  change |energyRoot M f t^3/gm M-energyRoot M f s^3/gm M| ≤ _
  rw [← sub_div,abs_div,abs_of_pos k]
  apply (div_le_div_of_nonneg_right (cubes (x:=energyRoot M f t) (y:=energyRoot M f s)
    (state a).positive (state (a.restrict i)).positive
    (r.root t (right_mem_Icc.mpr a.time)) (r.root s i)) k.le).trans
  rw [e_id a,e_id (a.restrict i),← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have z := mul_le_mul_of_nonneg_left (g.price.between a i) g.peak
  unfold clockFee
  rw [div_right_comm (8*A*J)]
  apply div_le_div_of_nonneg_right _ k.le
  simp only [div_eq_mul_inv] at z ⊢
  linarith only [z]

end Ephem
