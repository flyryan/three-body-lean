module

public import LineMarks.Heights

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open Polynomial

def foot (f : Biv K) := atColumn 0 f

omit [CharZero K] in
lemma intercept (f : Biv K) : (foot f).coeff 0 = (f.coeff 0).coeff 0 := by
  rw [foot,atColumn,coeff_map,coe_evalRingHom]
  exact (coeff_zero_eq_eval_zero (p:=f.coeff 0)).symm

omit [CharZero K] in
lemma on_ground (f : Biv K) (r : K) : eval r (foot f) = (pole f r).coeff 0 := by
  rw [foot,along,coeff_zero_eq_eval_zero]
  rfl

omit [CharZero K] in
lemma constant_eq {f : Biv K} {r w : K} (e : (pole f r).natDegree≤0) :
    evaluate r w f = (pole f r).coeff 0 := by
  change eval w (pole f r) = _
  rw [eval_eq_sum_range' (e.trans_lt (show 0<1 by decide)),sum_range_one,pow_zero,mul_one]

omit [CharZero K] in
lemma affine_eq {f : Biv K} {r w : K} (e : (pole f r).natDegree≤1) :
    evaluate r w f = eval r (foot f) + (pole f r).coeff 1 * w := by
  change eval w (pole f r) = _
  rw [eval_eq_sum_range' (e.trans_lt (show 1<2 by decide)),sum_range_succ,sum_range_one,
    pow_zero,mul_one,pow_one,on_ground]

lemma at7 (i : I) (h : Data p d) (ha : p.a=0) (hd0 : p.d=0) (r w : K) :
    evaluate r w (screen d 7)=low7 p - r * evenMoment d 2/32 := by
  rw [constant_eq (edge h r 0).1]
  have u : (pole (screen d 7) r).coeff 0 =
      (atZero d 7).coeff 0 + multiplier K 2 2 * (r*evenMoment d 2) := (edge h r 0).2
  rw [u,seven i h ha hd0,mult2]
  ring1

lemma at9 (i : I) (h : Data p d) (ha : p.a=0) (hd0 : p.d=0)
    (c : evenMoment d 2 = 0) (r w : K) :
    evaluate r w (screen d 9)=eval r (foot (screen d 9)) + high9 p*w := by
  rw [affine_eq (edge h r 1).1]
  have u : (pole (screen d 9) r).coeff 1 =
      (atZero d 9).coeff 1 + multiplier K 3 2 * (r*evenMoment d 2) := (edge h r 1).2
  rw [u,(ninth i h ha hd0).2,c,mul_zero,mul_zero,add_zero]

lemma at8 (i : I) (h : Data p d) (r w : K) :
    evaluate r w (screen d 8)=eval r (foot (screen d 8)) + high8 p*w := by
  rw [on_ground]
  change eval w (pole _ _) = _
  rw [eighth i h]
  simp

lemma at6 (i : I) (h : Data p d) (r w : K) : evaluate r w (screen d 6)=low6 p := by
  change eval w (pole _ _) = _
  rw [sixth i h,eval_C]

#print axioms at6
#print axioms at7
#print axioms at8
#print axioms at9

end

end LineMarks
