import ForceValueHessian

/-! The normal pairing is a ratio of polynomial data. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


variable (n : FullNormal.Normal m g Q N) (u : Equation g Q ψ p)
include n u

lemma proportional (W : Idx → E) :
    Oval.weight m g N W*FullNormal.test ψ Q p=
    FullNormal.test ψ W p*Oval.weight m g Q Q := by
  obtain ⟨a,f⟩ := n.reduce W
  have v := n.orthogonal f
  have r := (u.tangent _).mp f
  rw [right_sub,right_coeff,n.norm] at v
  rw [subtraction] at r
  linear_combination FullNormal.test ψ Q p*v-Oval.weight m g Q Q*r

lemma ratio (d : Delta g D) :
    Oval.weight m g (D ∘ N) (D ∘ Q)=
    second ψ (D ∘ Q) p*Oval.weight m g Q Q/FullNormal.test ψ Q p := by
  have z : FullNormal.test ψ Q p≠0 := mt (u.tangent Q).mpr n.rigid
  have b := congrArg D (n.orthogonal (W:=D ∘ Q) ⟨D,d,rfl⟩)
  rw [metric_rate m d,d.law.zero] at b
  apply (eq_div_iff z).mpr
  linear_combination FullNormal.test ψ Q p*b-proportional n u (D ∘ (D ∘ Q))-
    Oval.weight m g Q Q*(u.hessian d)

end
end Three.ForceValue
