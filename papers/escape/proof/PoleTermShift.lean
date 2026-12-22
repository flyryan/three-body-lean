import PoleTermLinear

/-! The shifted parameter at each point has the expected value and derivative. -/
namespace Three.PoleTerm
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology RealPole
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


variable (B : RealPole.Chart h K E)

lemma shift (a : ℝ) : Value B.pt (B.shift a) (B.real (a-h)) := by
  have v:=B.localData.vanish.add (B.pt.const (B.real (a-h)))
  rw [zero_add,map_sub, map_sub,show B.clock+B.pt.i (B.real h)+
    (B.pt.i (B.real a)-B.pt.i (B.real h))=B.shift a by unfold Chart.shift;ring] at v
  rwa [map_sub]

lemma step (a : ℝ) : B.d (B.shift a) = 1 := by
  rw [Chart.shift,B.law.add,B.step,B.fixed,add_zero]

lemma ok (l : a≠h) : B.real (a-h) ≠ 0 := (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr l)

lemma lift (a : ℝ) : B.into (B.shift a)=out (ExitGerm.put (fun t=>t+a)) := by
  rw [Chart.shift,map_add,B.time,B.lifting,←map_add]
  rfl

end
end Three.PoleTerm
