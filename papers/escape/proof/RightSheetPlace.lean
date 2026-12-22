import RightSheetZero

/-! Both conic charts use the same regular rational estimates. -/
namespace Three.RightSheet
noncomputable section
open Three RatioLocal RightNear
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E}


variable [CharZero E] (q : Chart G H t Z)
include q

omit [CharZero E] in
lemma Chart.same (k : H a=0) : D a=0 := by rw [q.shift,k,mul_zero]

lemma Chart.basic : at0 G t 0 ∧ at0 G Z 1 := by
  have a:=at0.origin G
  have b:=at0.const G G.law.one
  have d:=b.sub (a.pow 2)
  have e:(1:E)-0^2≠0:=by norm_num
  constructor
  · rw [q.ratio]
    have f:=((at0.nat G 2).mul a).div d e
    norm_num at f
    exact f
  rw [q.hyp]
  have f:=(b.add (a.pow 2)).div d e
  norm_num at f
  exact f

lemma Chart.adjust : ∃ ξ, at0 G ξ 1 ∧ ∀ x,H x=ξ*D x := by
  refine ⟨1/Z,?_,fun x=>?_⟩
  · simpa only [div_one] using (at0.const G G.law.one).div q.basic.2 one_ne_zero
  rw [q.shift,one_div,inv_mul_cancel_left₀ q.unit]

theorem Chart.first : Step G H t :=
  ⟨q.log.law,q.basic.1,⟨1,G.law.one,by rw [q.log.moves,one_mul]⟩,q.adjust⟩

theorem Chart.second : Step G H (t^2) := by
  refine ⟨q.log.law,by simpa using q.basic.1.pow 2,⟨2,?_,?_⟩,q.adjust⟩
  · rw [show (2:E)=1+1 by norm_num,G.law.add,G.law.one,zero_add]
  rw [pow_two,prodD q.log.law,q.log.moves];ring

end
end Three.RightSheet
