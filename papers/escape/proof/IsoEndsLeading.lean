import IsoEndsRows

/-! Possible finite leading values at zero and infinity. -/
namespace Three.IsoEnds
noncomputable section
open LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoRead
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {H : E → E} {z L : E} {e l X Y : K}


variable [CharZero K] [CharZero E]

theorem large_lead (u : Data P H z) (s : Large P H z L e) :
    Value P L 2 ∨ Value P L (1/2) := by
  have a := at_stack qᵢ pᵢ u.vanish (large_values u.vanish e)
  have g : ∀ r : ℚ, r<0 → (qᵢ : Row K).pole r ≠ 0 := by
    intro r n h
    have : r^2-3*r+2=0 := by
      exact_mod_cast (by simpa only [qᵢ,Row.pole,one_mul,neg_mul,←sub_eq_add_neg] using h :
        (r:K)^2-3*r+2=0)
    nlinarith
  obtain ⟨l,v⟩ := u.full _ (a.regular u s g)
  have y:=a.root u.quiet v s
  simp only [Row.leading,qᵢ] at y
  have d : (l-2)*(l-1/2)=0 := by linear_combination y/2
  rcases mul_eq_zero.mp d with x|x
  · exact Or.inl ((sub_eq_zero.mp x) ▸ v)
  · exact Or.inr ((sub_eq_zero.mp x) ▸ v)

theorem small_lead (u : Data P H z) (s : SmallEnd P H z L e) :
    Value P L 16 ∨ Value P L (8/3) := by
  have a := at_stack q₀ (p₀ e) u.vanish (small_values u.vanish)
  have g : ∀ r : ℚ, r<0 → (q₀ : Row K).pole r ≠ 0 := by
    intro r n h
    have : -1*r^2+4*r+ -3=0 := by
      exact_mod_cast (show -1*(r:K)^2+4*r+ -3=0 from h)
    nlinarith
  obtain ⟨l,v⟩ := u.full _ (a.regular u s g)
  have y:=a.root u.quiet v s
  simp only [Row.leading,q₀] at y
  have d : (l-16)*(l-8/3)=0 := by linear_combination -y/3
  rcases mul_eq_zero.mp d with x|x
  · exact Or.inl ((sub_eq_zero.mp x) ▸ v)
  · exact Or.inr ((sub_eq_zero.mp x) ▸ v)

end
end Three.IsoEnds
