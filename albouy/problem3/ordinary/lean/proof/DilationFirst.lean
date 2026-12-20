import DilationVertical

/-! The double bracket puts the time derivative of the vertical displacement among the tangent changes. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}
variable {H : E → E}
namespace Motion
variable (v : Motion m g Q U A F Z)
include v


lemma direction : bracket Z F ∘ Q=Z ∘ U := by
  rw [vec,v.q,v.fixed,zeroV v.flow.law,sub_zero]

lemma dilation [IsStrictOrderedRing E] (d : Delta g D) (e : D ∘ Q=t • Q) :
    D ∘ A=(-(2:E)*t) • A := by
  obtain ⟨_,_,j,rfl⟩ := v.force
  exact scale_force j d e

lemma force_fixed [IsStrictOrderedRing E] : Z ∘ A=0 := by
  have t := v.dilation v.vertical (v.fixed.trans (zero_smul E Q).symm)
  rwa [mul_zero,zero_smul] at t

lemma opposite [IsStrictOrderedRing E] : bracket Z F ∘ U= -(F ∘ (Z ∘ U)) := by
  rw [vec,v.u,v.force_fixed,zero_sub]

lemma transported [IsStrictOrderedRing E] : Moves g Q (F ∘ (Z ∘ U)) := by
  apply Moves.cancel (t:=-(2:E)) _ (neg_ne_zero.mpr two_ne_zero)
  refine ⟨_,(v.vertical.br v.flow).br v.flow,?_⟩
  rw [vec,v.q,v.direction,v.opposite]
  funext i
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma plane [IsStrictOrderedRing E] (h : narrow m g Q) (i : Moves g Q Q)
    (t : Moves g Q W) (o : Sphere.spin m g Q W=0) :
    ∃ a b : E, W=a • Q+b • (Z ∘ U) :=
  pair v.triangle h (radial_spin m g Q) v.zero i v.tangent (live v.triangle)
    v.nonradial o t

lemma transport [IsStrictOrderedRing E] (h : narrow m g Q) (i : Moves g Q Q)
    (t : Moves g Q W) (o : Sphere.spin m g Q W=0) : Moves g Q (F ∘ W) := by
  obtain ⟨a,b,e⟩ := v.plane h i t o
  exact liftV v.flow.law i v.tangent ⟨_,v.flow,rfl⟩ v.transported e

end Motion

end
end Three.Dilation
