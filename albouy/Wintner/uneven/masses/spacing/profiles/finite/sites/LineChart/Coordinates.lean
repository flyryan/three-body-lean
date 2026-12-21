module

public import LineChart.Basis

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


open LineJet

namespace Frame.Good

variable {F : Frame} {t m : ℝ} (h : F.Good t m)

lemma second (b : List4 ℝ) :
    h.axes.column b .second=F.low b/F.c t := by
  have p:=h.high_ne
  have q:=h.amplitude
  change (F.liftSize t m*F.low b-0*F.high b)/(F.c t*F.liftSize t m-F.c t*t*0)=_
  rw [zero_mul,mul_zero,sub_zero,sub_zero]
  field_simp

lemma third (b : List4 ℝ) :
    h.axes.column b .third=F.out t b/F.liftSize t m := by
  have p:=h.high_ne
  have q:=h.amplitude
  change (F.c t*F.high b-F.c t*t*F.low b)/(F.c t*F.liftSize t m-F.c t*t*0)=_
  rw [mul_zero,sub_zero,out]
  field_simp

lemma lift_pow (i j : ℕ) :
    m*F.c t^i*(F.liftSize t m)^j=m^(j+1)*F.c t^(i+3*j)*F.D t^j := by
  rw [liftSize,mul_pow,mul_pow,pow_add (F.c t),pow_mul (F.c t),pow_succ m]
  ring

lemma one (i j : ℕ) :
    h.axes.sample i j .first =
      m^(j+1)*(F.c t^(i+3*j)*F.D t^j*Axes.lead (F.raw t i j)) := by
  rw [h.measure,lift_pow]
  change _*Axes.lead _=_
  ring

lemma two (i j : ℕ) (l : 0 < i+j) :
    h.axes.sample i j .second =
      m^(j+1)*(F.c t^(i+3*j-1)*F.D t^j*F.low (F.raw t i j)) := by
  rw [h.measure,h.second,lift_pow,←Nat.sub_add_cancel (show 1 ≤ i+3*j by omega),pow_succ (F.c t)]
  have q:=h.amplitude
  rw [show i+3*j-1+1-1=i+3*j-1 by omega]
  field_simp

lemma cross (i j : ℕ) :
    h.axes.sample i (j+1) .third =
      m^(j+1)*(F.c t^(i+3*j)*F.D t^j*F.edgeOut t i (j+1)) := by
  rw [h.measure,h.third,pow_succ (F.liftSize t m),←mul_assoc,
    mul_assoc (_*_) (F.liftSize t m),mul_div_cancel₀ _ h.high_ne,lift_pow,edgeOut]
  ring

lemma pure (i : ℕ) :
    h.axes.sample (i+3) 0 .third = m^0*(F.c t^i*F.quotient t (i+3)) := by
  have d:=h.node
  have q:=h.amplitude
  have a:=h.scalar
  rw [h.measure,h.third,pow_zero,mul_one,pow_zero,one_mul,pow_add,quotient,edgeOut,liftSize]
  field_simp

lemma fit : h.axes.Fit := by
  refine ⟨Axes.central h.central,?_,?_⟩
  · rw [h.measure,h.third,raw_zero,show F.out t (Strait.moment (F.N t) F.X (Y t) 1)=0 from
      F.first_N t,zero_div,mul_zero]
  have z : F.out t (F.raw t 2 0)= -F.c t*F.D t := by
    rw [c,neg_neg,quotient,edgeOut,div_mul_cancel₀ _ h.node]
  have d:=h.node
  have q:=h.amplitude
  have a:=h.scalar
  rw [h.measure,h.third,z,pow_zero,mul_one,liftSize]
  field_simp

end Frame.Good

end

end LineChart
