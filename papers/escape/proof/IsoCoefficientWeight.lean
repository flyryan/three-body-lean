import IsoDerivativeFinal

/-! Scale invariance of the coordinate and weight minus one of the potential. -/
namespace Three.IsoCoefficient
noncomputable section
open ZPlane LogPole LinePole LineField LineChart IsoDerivative Polynomial
variable {K E : Type*} [Field K] [Field E] {δ : K → K} {φ : K[X] →+* E}
  {D Z : E → E} {k j h r s : K}


variable (t : LineField.Chart φ D Z δ) (g : IsoParameters.Input δ k j h r s)
include t g

lemma axis : Z (IsoParameters.coordinate φ k j)=0 := by
  have n : φ X≠0 := (map_ne_zero_iff _ t.inj).mpr X_ne_zero
  obtain ⟨u,v⟩:=g.freeze t.dz
  rw [IsoParameters.coordinate,IsoCover.base,t.dy.add,prodD t.dy,(t.value _).2,
    (t.value _).2,t.dy.add,LineResidue.inv t.dy n,t.variable.2,u,v]
  simp

lemma weight :
    Z (IsoParameters.energy φ k j h r s) =
      φ (C h) - IsoParameters.energy φ k j h r s := by
  have n : φ X≠0 := (map_ne_zero_iff _ t.inj).mpr X_ne_zero
  obtain ⟨a,b⟩:=IsoParameters.clear t.inj g.toShape
  rw [IsoParameters.energy,t.dy.add,t.dy.add,(t.value _).2,g.dh,
    IsoRatio.quotient t.dy a,IsoRatio.quotient t.dy b,(t.value _).2,(t.value _).2,
    g.dr,g.ds,t.dy.add,axis t g,t.dy.one,t.dy.sub,LineResidue.inv t.dy n,t.variable.2]
  simp only [map_zero,map_neg,neg_zero,zero_mul,zero_add,mul_zero,
    zero_div,sub_zero,add_zero,neg_div]
  ring

end
end Three.IsoCoefficient
