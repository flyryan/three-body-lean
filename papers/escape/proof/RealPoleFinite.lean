import RealPoleTest

/-! Restriction to a finite extension containing the algebraic primitive. -/
namespace Three.RealPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


theorem finite [IsAlgClosed K] (m : Param i s j) [IsAlgClosed E]
    (t : D s=1) (l : Law D) (p : ∀ c,D (i c)=0)
    (alg : IsAlgebraic j.fieldRange x)
    (through : E →+* Ambient) (time : through s=out ExitGerm.time)
    (z : ∀ c,through (i (k c))=out (ExitGerm.k c))
    (e : through (D x)=out (ExitGerm.put f)) (b : Test h f a) : a=0 := by
  obtain ⟨S,dim,_,hx⟩:=LineAdjoin.split alg
  obtain ⟨U,law,step,fixed,rel⟩:=LineAdjoin.restrict S m l t p
  have ch:=LinePlaces.charts (LineAdjoin.parameter S) (LineAdjoin.base S).finite law step fixed
  obtain ⟨P,ip,g⟩:=ch.place (-k h)
  rw [←ip,map_neg,sub_neg_eq_add] at g
  let B : Chart h K S :=
    ⟨P,U,localMap S (coordinate K),k,through.comp (embedding S),law,step,
      fun c=>by rw [ip]; exact fixed c,
      fun c=>by rw [RingHom.comp_apply,ip];exact (congrArg through (constant_eq S m (k c))).trans (z c),
      (congrArg through (coordinate_eq S m)).trans time,g⟩
  obtain ⟨r,jr,read⟩:=b B
  have eq : B.d ⟨x,hx⟩=r := by
    apply B.into.injective
    change through (embedding S (U ⟨x,hx⟩))=_
    rw [←rel,jr]
    exact e
  exact (map_eq_zero k).mp (read.cancel B.localData B.law eq)

end
end Three.RealPole
