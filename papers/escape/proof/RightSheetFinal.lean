import RightSheetPlace

/-! The scaled vertical coordinate agrees with one to second order. -/
namespace Three.RightSheet
noncomputable section
open Three RatioLocal RightNear
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E}


variable [CharZero E] (q : Chart G H t Z)
include q

lemma Chart.square : Near G (t^2) Z 1 := by
  have m:=q.basic.2
  have o:at0 G (1/(1+Z)) (1/(1+1)) :=
    (at0.const G G.law.one).div ((at0.const G G.law.one).add m) (by norm_num)
  have i:1+Z≠0:=(rational q.log.nz q.rel).1
  refine ⟨G.law.one,m,_,_,o,?_⟩
  field_simp
  linear_combination q.rel

theorem Chart.linear : Near G t Z 1 := by
  obtain ⟨f,c,w,v⟩:=q.square.remainder
  refine ⟨G.law.one,q.basic.2,_,_,q.basic.1.mul w,?_⟩
  linear_combination v

omit [CharZero E] in
lemma Chart.reverse : (-Z)^2=1+t^2 := by rw [neg_sq,q.rel]

omit [CharZero E] in
lemma Chart.joint : (t/(1-Z))*s= -1 := by
  have p : (1-Z)*(1+Z)= -(t^2):=by linear_combination -q.rel
  rw [q.param,div_mul_div_comm,←pow_two,p]
  rw [div_neg,div_self (pow_ne_zero _ q.log.nz)]

end
end Three.RightSheet
