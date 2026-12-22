import ForceValueField

/-! Choose a tangent over the smaller field with the same spin. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


lemma Retraction.project_test {π : E →+ E} (l : Retraction H₀ π) (i : InField H₀ ψ)
    (U : Idx → E) (p : RealPhase.Data.Restriction.R) :
    FullNormal.test ψ (π ∘ U) p=π (FullNormal.test ψ U p) := by
  rw [FullNormal.test,FullNormal.test,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_comm,mul_comm (U j),l.times (i _)]
  rfl

theorem replace (u : Equation g Q ψ p) (g₀ : InField H₀ g) (q : InField H₀ Q)
    (t : Dilation.Moves g Q U) (s : InField H₀ (Sphere.spin m g Q U)) :
    ∃ D, Delta g D ∧ InField H₀ (D ∘ Q) ∧ Sphere.spin m g Q (D ∘ Q)=Sphere.spin m g Q U := by
  obtain ⟨π,l⟩ := project H₀
  have h : Dilation.Moves g Q (π ∘ U) := by
    rw [u.tangent,l.project_test (u.polys g₀ q),(u.tangent U).mp t,map_zero]
  obtain ⟨D,d,e⟩ := h
  refine ⟨D,d,?_,?_⟩
  · rw [e]
    exact fun i => l.image (U i)
  rw [e,←l.spin q g₀,l.apply s]

end
end Three.ForceValue
