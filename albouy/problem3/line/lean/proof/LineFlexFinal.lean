import LineFlexRestrict

/-! Changing shape at zero energy gives a real velocity variation at fixed positions -/
namespace Three.LineFlex
noncomputable section
open ZPlane LineReal LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


theorem via_complex [CharZero L] (b : Place c e j) (d : LineReal.System c x y u v F 0 a w r s t)
    (k : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (n : u^2+v^2 ≠ 0) (y₀ : x*v-y*u ≠ 0) : Flex F x y u v := by
  obtain ⟨D,m⟩ := b.extension d.law d.fixed
  have y₁ : LineConstants.Motion (inner m) (constants m.law).subtype
      (up e j x y) (down e j x y) (up e j u v/2) (down e j u v/2)
      D 0 a w r s t := by
    have l := LineReal.laws b d k m
    rw [Complex.ofReal_zero,zero_div] at l
    exact ⟨l,fun z => z.property⟩
  obtain ⟨i₀,e₀⟩ := speeds e j n
  apply restrict m e₀
  apply LineConstants.changing y₁ k ar as₀ at₀ i₀ e₀
  rw [determinant]
  exact mul_ne_zero ((map_ne_zero_iff j j.injective).mpr Complex.I_ne_zero)
    ((map_ne_zero_iff e e.injective).mpr y₀)

theorem changing [CharZero E] (d : LineReal.System c x y u v F 0 a w r s t)
    (k : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (n : u^2+v^2 ≠ 0) (y₀ : x*v-y*u ≠ 0) : Flex F x y u v := by
  obtain ⟨j,b⟩ := lift_complex c (algebraMap E (AlgebraicClosure E))
  exact via_complex b d k ar as₀ at₀ n y₀

theorem ordered [LinearOrder E] [IsStrictOrderedRing E]
    (d : LineReal.System c x y u v F 0 a w r s t)
    (k : LineNormals.independent a w) (ar : 0 < r) (as₀ : 0 < s) (at₀ : 0 < t)
    (y₀ : x*v-y*u ≠ 0) : Flex F x y u v := by
  apply changing d k ar as₀ at₀ _ y₀
  intro h
  have l : u = 0 := by nlinarith only [h,sq_nonneg v]
  have z : v = 0 := by nlinarith only [h,sq_nonneg u]
  exact y₀ (by rw [l,z,mul_zero,mul_zero,sub_zero])

end
end Three.LineFlex
