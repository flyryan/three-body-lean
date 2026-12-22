import ShearScaleMotion

/-! Obtain a shear tangent to the actual position relation. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E}


theorem choose (s : SphereSlice.Locus m g Q N k o W a μ h) (z : Rigidity.Newton m g Q r f) :
    ∃ D R, Shift g Q W R (r .y) a h D := by
  obtain ⟨b,D,d,j⟩ := s.n.reduce (pack (Ruler.y Q) 0)
  have t : Sphere.Flat o (pack (Ruler.y Q) 0) := ⟨s.axis.plane.2,dot_zero o⟩
  have p : Sphere.Flat o (D ∘ Q) := by
    rw [j]
    exact t.diff (flat_scale s.axis.plane b)
  obtain ⟨k₀,h₀⟩ := s.fixed d p
  have l := (z.positive .y).ne'
  have i : Q=r .y • ((r .y)⁻¹ • Q) := (smul_inv_smul₀ l _).symm
  exact ⟨D,_,d,i,l,normalized d.law (z.length .y) z.triangle j i l,
    s.coeff.constants d,k₀,h₀⟩

end
end Three.ShearScale
