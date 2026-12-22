import ForceValueNormal

/-! The amended normal force scalar belongs to the position and curvature field. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


def Rational (m : Data) (g : ℝ →+* E) (Q N A : Idx → E) (k : E) :=
  ∀ {H₀ : Subfield E}, InField H₀ g → InField H₀ Q → k∈H₀ →
    Oval.weight m g (N-(2*k) • Q) A∈H₀

theorem force (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
    (y : Mixed.Curvature m g Q U N k) (u : Equation g Q ψ p)
    (g₀ : InField H₀ g) (q : InField H₀ Q) (k₀ : k∈H₀)
    (s : InField H₀ (Sphere.spin m g Q U)) (e : Torque.energy m g Q U A∈H₀) :
    Oval.weight m g (N-(2*k) • Q) A∈H₀ := by
  obtain ⟨D,d,w,j⟩ := replace u g₀ q v.velocity s
  have i := u.polys g₀ q
  rw [balance v n y d rfl j,ratio n u d]
  exact H₀.sub_mem (H₀.sub_mem (H₀.mul_mem k₀ (g₀.metric w w m))
    (H₀.div_mem (H₀.mul_mem (i.second_mem w p) (g₀.metric q q m)) (i.diff q p)))
    (H₀.mul_mem k₀ e)

end
end Three.ForceValue
