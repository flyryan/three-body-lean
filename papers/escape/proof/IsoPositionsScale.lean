import IsoPositionsSpan

/-! The positions have a radial variation whether or not the first witness moves them. -/
namespace Three.IsoPositions
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} {W : E → E}


theorem radial [CharZero E] (m : Motion c e F x y u v R α γ) (j : area x y u v≠0)
    (n : u^2+v^2≠0) :
    ∃ U, Law U ∧ (∀ t, F t=0 → U t=0) ∧ U x=x ∧ U y=y := by
  obtain ⟨W,l,f,r,w,g⟩ := IsoRatio.vary m j
  have z:=altitude m l w
  by_cases a : W x=0
  · have b : W y=0 := by rw [z,a,mul_zero]
    have c:=nontrivial m l f a w g
    have h:=perpendicular m l f a r
    refine radial_pair m.law (law_bracket l m.law) ?_ ?_
    · intro t k
      rw [bracket,k,l.zero,f _ k,m.law.zero,sub_zero]
    rw [bracket,bracket,m.left,m.right,a,b,m.law.zero,sub_zero,sub_zero]
    exact transverse n c h
  exact radial_one l f m.nx a z

theorem kinetic [LinearOrder E] [IsStrictOrderedRing E] (j : area x y u v≠0) :
    u^2+v^2≠0 := by
  intro n
  have a : u=0 := by nlinarith only [n,sq_nonneg v]
  have b : v=0 := by nlinarith only [n,sq_nonneg u]
  exact j (by rw [area,a,b,mul_zero,mul_zero,sub_zero])

end
end Three.IsoPositions
