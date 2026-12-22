import CircleProjection

/-! The center is fixed by vertical derivations. Its distance to the generic velocity is nonzero. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma split (h : narrow m g Q) : ∃ R H, Split m g Q U R H :=
  project v.triangle h ⟨v.tangent,v.zero⟩ ⟨v.second,v.zero_second⟩
    v.active v.independent v.energy

lemma center_fixed (e : Split m g Q U R H) : Z ∘ R=0 := by
  apply vanish (m:=m) (g:=g) (Q:=Q)
  · intro Y y
    have i := congrArg Z (e.perpendicular Y y)
    rw [metric_rate m v.vertical,e.perpendicular _ (y.vertical v.vertical v.fixed),
      add_zero,v.vertical.law.zero] at i
    exact i
  rw [show R=U-H from eq_sub_of_add_eq e.sum.symm,subV v.vertical.law]
  exact allowed.sub ⟨v.tangent,v.zero⟩ (e.tangent.vertical v.vertical v.fixed)

lemma radial_change (e : Split m g Q U R H) : Z ∘ H=Z ∘ U := by
  conv => rhs;rw [e.sum,addV v.vertical.law,center_fixed v e,zero_add]

lemma nonzero (e : Split m g Q U R H) : H≠0 := by
  intro k
  exact v.active (by rw [←radial_change v e,k,zeroV v.vertical.law])

omit [IsStrictOrderedRing E] in
lemma right_angle (e : Split m g Q U R H) : Oval.weight m g H (Z ∘ U)=0 := by
  have i := v.energy
  conv at i => lhs;arg 3;rw [e.sum]
  rw [Oval.lin,e.perpendicular _ ⟨v.tangent,v.zero⟩,zero_add] at i
  exact i

lemma apart (e : Split m g Q U R H) (c : E) : H≠c • (Z ∘ U) := by
  intro l
  have y := right_angle v e
  rw [l,Oval.coeff] at y
  have z := (mul_eq_zero.mp y).resolve_right (Oval.positive m g v.active).ne'
  exact nonzero v e (by rw [l,z,zero_smul])

end
end Three.Circle
