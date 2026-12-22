import IsoPositionsScale

/-! A free pair of positions over every field of constants, with a real corollary. -/
namespace Three.IsoPositions
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} {W : E → E}


variable [CharZero E] {K : Type*} [Field K] {i : K →+* E}

theorem independent (m : Motion c e F x y u v R α γ) (j : area x y u v≠0)
    (n : u^2+v^2≠0) (g : ∀ t, F (i t)=0) :
    LineChart.Free i x y := by
  obtain ⟨W,l,f,a,b⟩ := radial m j n
  refine ⟨_,W,(l.scale v).minus (m.law.scale y),l,
    fun t => ?_,fun t => f _ (g t),?_,?_,?_⟩
  · rw [f _ (g t),g,mul_zero,mul_zero,sub_zero]
  · rw [a,m.left,mul_comm v]
    exact j
  · rw [b,m.right,mul_comm v,sub_self]
  rw [b]
  exact fun h => IsoRatio.nonzero m j (by rw [h,zero_div])

theorem free_at_energy [LinearOrder E] [IsStrictOrderedRing E]
    (m : Motion c e F x y u v R α γ) (j : area x y u v≠0) :
    LineChart.Free (LineFlex.constants m.law).subtype x y :=
  independent m j (kinetic j) (fun t => t.property)

theorem embed [LinearOrder E] [IsStrictOrderedRing E]
    (m : Motion c e F x y u v R α γ) (j : area x y u v≠0) :
    ∃ f g, LineChart.Placed c x y f g :=
  (independent m j (kinetic j) m.fixed).exists_pair

end
end Three.IsoPositions
