import ForceValueReplace

/-! Differentiate a defining polynomial once more along its tangent. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


open MvPolynomial

def second (ψ : RealPhase.Data.Restriction.R →+* E) (W : Idx → E)
    (p : RealPhase.Data.Restriction.R) :=
  ∑ i, W i*FullNormal.test ψ W (pderiv i p)

lemma InField.second_mem (l : InField H₀ ψ) (w : InField H₀ W)
    (p : RealPhase.Data.Restriction.R) : second ψ W p∈H₀ :=
  H₀.sum_mem fun _ _ => H₀.mul_mem (w _) (l.diff w _)

lemma Equation.hessian (u : Equation g Q ψ p) (d : Delta g D) :
    FullNormal.test ψ (D ∘ (D ∘ Q)) p+second ψ (D ∘ Q) p=0 := by
  have e := congrArg D ((u.tangent _).mp ⟨D,d,rfl⟩)
  have a {α : Type} (s : Finset α) (f : α → E) : D (∑ i∈s, f i)=∑ i∈s, D (f i) :=
    map_sum (show E →+ E from ⟨⟨D,d.law.zero⟩,d.law.add⟩) f s
  rw [FullNormal.test,a,d.law.zero] at e
  simp only [prodD d.law,u.rate d,Finset.sum_add_distrib] at e
  exact e

lemma subtraction (ψ : RealPhase.Data.Restriction.R →+* E) (V Q : Idx → E) (a : E)
    (p : RealPhase.Data.Restriction.R) :
    FullNormal.test ψ (V-a • Q) p=FullNormal.test ψ V p-a*FullNormal.test ψ Q p := by
  simp only [FullNormal.test,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,Finset.mul_sum]

end
end Three.ForceValue
