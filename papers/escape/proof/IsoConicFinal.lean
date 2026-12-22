import IsoConicFree

/-! The physical solution supplies independent parameters and a noncritical velocity ratio. -/
namespace Three.IsoConic
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {I k j x y u v R d T z α e : E}


variable {c : ℝ →+* E} {r : ℝ} {γ : E} {F : E → E}

theorem coordinates (m : Motion c r F x y u v R α γ) (w : area x y u v≠0)
    (g : Frame I k j) (b : k^2=γ)
    (f : F k=0) (a : F j=0) (s : F I=0) :
    ∃ T, Cover I k j x y (x*R) T ∧
      LineChart.Free (LineFlex.constants m.law).subtype T (down I x y) ∧
      vel I u v/bar I u v ≠ A k j T := by
  have r₁ := IsoNull.position m w
  obtain ⟨T,t⟩ := cover g m.nx r₁ (mul_ne_zero m.nx m.nr) (by
    rw [b,IsoPositions.distance m])
  obtain ⟨W,l,h,p,q⟩ := IsoNull.radial m w
  refine ⟨T,t,free t m.law l (fun z => z.property) h f a s m.left m.right p q w,?_⟩
  have e : up I x y/down I x y = A k j T := by rw [t.upper,mul_div_cancel_left₀ _ t.nz]
  rw [←e]
  exact difference g.sq w r₁ (IsoNull.velocity m w)

end
end Three.IsoConic
