module

public import LinePivot.Basis

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset LineJet

namespace Frame.Good

variable {F : Frame} {t m : ℝ} (h : F.Good t m)

lemma pivot_second (b : List4 ℝ) :
    h.pivot.column b .second=F.low b := by
  have p:=h.level_ne
  change (F.levelSize t m*F.low b-0*F.high b)/(1*F.levelSize t m-t*0)=_
  rw [zero_mul,mul_zero,sub_zero,sub_zero,one_mul]
  exact mul_div_cancel_left₀ _ p

lemma pivot_third (b : List4 ℝ) :
    h.pivot.column b .third=F.out t b/F.levelSize t m := by
  change (1*F.high b-t*F.low b)/(1*F.levelSize t m-t*0)=_
  rw [one_mul,one_mul,mul_zero,sub_zero,out]

lemma level_pow (j : ℕ) :
    m*(F.levelSize t m)^j=m^(j+1)*F.c t^j*F.D t^j := by
  rw [levelSize,mul_pow,mul_pow,pow_succ m]
  ring

lemma low_first (i j : ℕ) :
    h.pivot.sample i j .first =
      m^(j+1)*(F.c t^j*F.D t^j*Axes.lead (F.raw t i j)) := by
  rw [h.pivot_measure,level_pow]
  change _*Axes.lead _=_
  ring

lemma low_second (i j : ℕ) :
    h.pivot.sample i j .second =
      m^(j+1)*(F.c t^j*F.D t^j*F.low (F.raw t i j)) := by
  rw [h.pivot_measure,h.pivot_second,level_pow]
  ring

lemma low_cross (i j : ℕ) :
    h.pivot.sample i (j+1) .third =
      m^(j+1)*(F.c t^j*F.D t^j*F.edgeOut t i (j+1)) := by
  rw [h.pivot_measure,h.pivot_third,pow_succ (F.levelSize t m),←mul_assoc,
    mul_assoc (_*_) (F.levelSize t m),mul_div_cancel₀ _ h.level_ne,level_pow,edgeOut]
  ring

lemma low_pure (i : ℕ) :
    h.pivot.sample i 0 .third = F.quotient t i/F.c t := by
  have d:=h.node
  have q:=h.amplitude
  have a:=h.scalar
  rw [h.pivot_measure,h.pivot_third,pow_zero,mul_one,quotient,edgeOut,levelSize]
  field_simp

lemma pivot_fit : h.pivot.Fit := by
  refine ⟨Axes.central h.pivot_central,?_,?_⟩
  · rw [h.pivot_measure,h.pivot_third,raw_zero,
      show F.out t (Strait.moment (F.N t) F.X (Y t) 1)=0 from
        F.first_N t,zero_div,mul_zero]
  rw [h.low_pure]
  have z:=h.amplitude
  rw [c] at z ⊢
  rw [neg_ne_zero] at z
  rw [div_neg,div_self z]

end Frame.Good

end

end LineChart
