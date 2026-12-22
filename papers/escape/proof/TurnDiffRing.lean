import TurnCubicFinal

/-! Regular functions whose difference is divisible locally by W. -/
namespace Three.TurnDiff
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W x' y' : E}


structure Agree (P : LineValue.Point K E) (W x x' : E) : Prop where
  left : x∈P.S
  right : x'∈P.S
  diff : (x-x')/W∈P.S

namespace Agree
omit [CharZero K] [CharZero E] in
lemma same (W : E) (h : x∈P.S) : Agree P W x x := by
  exact ⟨h,h,by simpa only [sub_self,zero_div] using P.S.zero_mem⟩

omit [CharZero K] [CharZero E] in
lemma const (W : E) (P : LineValue.Point K E) (a : K) :
    Agree P W (P.i a) (P.i a) := same _ (P.constant a)

omit [CharZero K] [CharZero E] in
lemma add (f : Agree P W x x') (g : Agree P W y y') :
    Agree P W (x+y) (x'+y') := by
  refine ⟨P.S.add_mem f.left g.left,P.S.add_mem f.right g.right,?_⟩
  rw [show x+y-(x'+y')=x-x'+(y-y') by ring,add_div]
  exact P.S.add_mem f.diff g.diff

omit [CharZero K] [CharZero E] in
lemma sub (f : Agree P W x x') (g : Agree P W y y') :
    Agree P W (x-y) (x'-y') := by
  refine ⟨P.S.sub_mem f.left g.left,P.S.sub_mem f.right g.right,?_⟩
  rw [show x-y-(x'-y')=x-x'-(y-y') by ring,sub_div]
  exact P.S.sub_mem f.diff g.diff

omit [CharZero K] [CharZero E] in
lemma mul (f : Agree P W x x') (g : Agree P W y y') :
    Agree P W (x*y) (x'*y') := by
  refine ⟨P.S.mul_mem f.left g.left,P.S.mul_mem f.right g.right,?_⟩
  rw [show x*y-x'*y'=y*(x-x')+x'*(y-y') by ring,add_div,mul_div_assoc,mul_div_assoc]
  exact P.S.add_mem (P.S.mul_mem g.left f.diff) (P.S.mul_mem f.right g.diff)

omit [CharZero K] [CharZero E] in
lemma sq (f : Agree P W x x') : Agree P W (x^2) (x'^2) := by
  simpa only [pow_two] using f.mul f

end Agree

end
end Three.TurnDiff
