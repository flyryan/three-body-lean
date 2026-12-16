module

public import ThreeBody.SpatialTripleLimitMomentum

/-! # The radial member collapses strictly before time one -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}

open Horizon Horizon.PositiveTime Sundman.RadialSeries

variable (hg : 0<G)

lemma placed : centered (masses G hg) here=here := by
  rw [centered,center]
  exact sub_zero _

lemma still (a b : ℝ) : centered (masses G hg) (speed a b)=speed a b := by
  rw [centered,balance]
  exact sub_zero _

lemma sum : here.1+here.2.1+here.2.2=0 := by
  ext i
  fin_cases i <;> norm_num [here]

lemma aligned : RadialTime.Aligned (masses G hg) here (speed 1 0) := by
  rw [RadialTime.Aligned,still,placed,rate,size,gravity]
  constructor
  · norm_num [speed]
  obtain ⟨h₁,h₂,h₃⟩ := sides
  have h : - (G/√2)/18= -3*G*((3*√2)^3)⁻¹ := by
    field_simp
    rw [sq_sqrt (by norm_num)]
    ring
  simp only [Masses.accel,masses,ThreeBody.pull,h₁,h₂,h₃,one_smul,h]
  have ha := eq_neg_of_add_eq_zero_right sum
  apply Prod.ext
  · simp only [Prod.smul_fst,ha]
    module
  apply Prod.ext <;> simp only [Prod.smul_snd,Prod.smul_fst,ha] <;> module

def date (G : ℝ) := initialTime (9-G/√2) 18 18

lemma when : firstTime (masses G hg) here (speed 1 0)=date G := by
  rw [firstTime,date,energy _ (by norm_num),size,rate]
  norm_num

include hg in
theorem bounds (hle : G≤9*√2) : date G∈Ico (2/3:ℝ) 1 := by
  have hs : 0 ≤ 9-G/√2 := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hle)
  have ht : 2*(9-G/√2)*18 < (18:ℝ)^2 := by
    linarith only [show 0<G/√2 by positivity]
  unfold date
  rcases hs.eq_or_lt with he|he
  · rw [←he,Sundman.RadialSeries.parabolic (by norm_num) (by norm_num)]
    norm_num
  have h := positive he (by norm_num) (by norm_num) ht
  norm_num at h
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem zero_date : date (9*√2)=2/3 := by
  rw [date,mul_div_cancel_right₀ _ (by positivity),sub_self,
    Sundman.RadialSeries.parabolic (by norm_num) (by norm_num)]
  norm_num

end TripleLimit
end ThreeBody.Space
