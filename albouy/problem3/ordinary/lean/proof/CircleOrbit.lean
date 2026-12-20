import CircleCenter

/-! Differentiating the velocity circle gives a nonzero radial coefficient and its logarithmic derivative. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma frame (q : narrow m g Q) (e : Split m g Q U R H) (x : allowed m g Q X) :
    ∃ a b : E, X=a • (Z ∘ U)+b • H :=
  pair v.triangle q v.zero e.tangent.2 v.tangent e.tangent.1 v.active (apart v e) x.2 x.1

lemma turn (q : narrow m g Q) (e : Split m g Q U R H) :
    ∃ a b : E, Z ∘ (Z ∘ U)=a • (Z ∘ U)+b • H ∧ b≠0 ∧ Z b=2*a*b := by
  obtain ⟨a,b,k⟩ := frame v q e ⟨v.second,v.zero_second⟩
  have h := right_angle v e
  have i := congrArg Z h
  have j := (Oval.sym m g (Z ∘ U) H).trans h
  rw [metric_rate m v.vertical,radial_change v e,Oval.sym m g H (Z ∘ (Z ∘ U)),
    k,Oval.lin,Oval.coeff,Oval.coeff,j,mul_zero,zero_add,v.vertical.law.zero] at i
  refine ⟨a,b,k,fun z => v.independent a (by rw [k,z,zero_smul,add_zero]),?_⟩
  have r := congrArg Z i
  rw [v.vertical.law.add,prodD v.vertical.law,metric_rate m v.vertical,
    metric_rate m v.vertical,v.vertical.law.zero,radial_change v e,j,h,
    Oval.sym m g (Z ∘ U) (Z ∘ (Z ∘ U)),k,Oval.lin,Oval.coeff,Oval.coeff,h] at r
  apply mul_right_cancel₀ (Oval.positive m g (nonzero v e)).ne'
  linear_combination r-2*a*i

end
end Three.Circle
