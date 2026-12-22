import LineFlexCoords

/-! A real variation fixing every physical constant -/
namespace Three.LineFlex
noncomputable section
open ZPlane LineReal LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


variable [CharZero L]

lemma restrict (m : Lift e j F D) (k : down e j u v / 2 ≠ 0)
    (t : Varies (constants m.law).subtype (up e j x y) (down e j x y)
      (up e j u v / 2) (down e j u v / 2)) : Flex F x y u v := by
  obtain ⟨W,d,f,l,n,b⟩ := t
  have z (a : E) (a₀ : F a = 0) : W (e a) = 0 := by
    refine f ⟨e a,?_⟩
    change D (e a) = 0
    rw [m.extends_real,a₀,map_zero]
  obtain ⟨s,t⟩ := stationary d l n
  rcases moves d k b with a|a
  · obtain ⟨U,y₀,c,q⟩ := LineZero.restrict e d a
    exact ⟨U,y₀,fun r h => c _ (z r h),c _ s,c _ t,Or.inl (q.symm ▸ one_ne_zero)⟩
  obtain ⟨U,y₀,c,q⟩ := LineZero.restrict e d a
  exact ⟨U,y₀,fun r h => c _ (z r h),c _ s,c _ t,Or.inr (q.symm ▸ one_ne_zero)⟩

lemma speeds (e : E →+* L) (j : ℂ →+* L) (n : u^2+v^2 ≠ 0) :
    up e j u v/2 ≠ 0 ∧ down e j u v/2 ≠ 0 := by
  have y := (map_ne_zero_iff e e.injective).mpr n
  rw [←LineReal.norm e j] at y
  exact ⟨div_ne_zero (left_ne_zero_of_mul y) (by norm_num),
    div_ne_zero (right_ne_zero_of_mul y) (by norm_num)⟩

end
end Three.LineFlex
