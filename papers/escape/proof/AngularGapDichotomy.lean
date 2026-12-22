import AngularGapFlight

/-! A moving line of algebraically free velocities cannot occur in this chart. -/
namespace Three.AngularGap
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV Charted
variable {k K E : Type*} [Field k] [Field K] [Field E] {P : Body K}
  {S : Subring K} {ι : k →+* K} {σ : UV K →+* E} {F : E → E} {w : K}

/-- Either there is no algebraic relation at all on the two plus
velocities or both are algebraic. -/
theorem Flight.dichotomy [CharZero K] (M : P.Model ι.range)
    (s : Flight P ι.range w σ F) :
    Function.Injective σ ∨ (RingHom.ker σ).IsMaximal := by
  rcases principal_or_maximal σ with ⟨p,ker⟩|e
  · obtain ⟨D,d⟩ := Charted.newton M s.spin
    have n := (ker p).mpr (dvd_refl _)
    have st : p∣D p := (ker _).mp (by rw [s.derive M d,n,s.law.zero,mul_zero])
    obtain ⟨b,m,e⟩ := (PlanarGap.polynomials M d p).mp st
    rw [e,map_mul,map_pow] at n
    have z := (map_eq_zero_iff _ (σ.comp c).injective).mp
      ((mul_eq_zero.mp n).resolve_right (pow_ne_zero _ (s.determinant M)))
    left
    rw [injective_iff_map_eq_zero]
    intro u
    rw [ker,e,z,map_zero,zero_mul,zero_dvd_iff]
    exact id
  exact Or.inr e

theorem Flight.gap [CharZero K] (M : P.Model ι.range) (s : Flight P ι.range w σ F) :
    Function.Injective σ ∨
      (AlgebraicOver (σ.comp c) (σ U) ∧ AlgebraicOver (σ.comp c) (σ UV.V)) :=
  (s.dichotomy M).imp_right fun m => ⟨UV.algebraic m U,UV.algebraic m UV.V⟩

theorem Flight.velocities [CharZero K] (M : P.Model ι.range) (s : Flight P ι.range w σ F) :
    Function.Injective σ ∨
      ∀ Z : E → E, Law Z → (∀ a : K, Z (σ (c a))=0) →
        Z (σ U)=0 ∧ Z (σ UV.V)=0 ∧ Z (F (σ (c P.y)))=0 ∧ Z (F (σ (c P.d)))=0 := by
  rcases s.gap M with e|⟨a,b⟩
  · exact Or.inl e
  right
  intro Z z h
  have u := a.fixed z h
  have v := b.fixed z h
  have x := congrArg Z s.angular
  have y := congrArg Z s.energy
  simp only [z.add,prodD z,u,v,h,zero_mul,mul_zero,zero_add,add_zero] at x y
  have det := s.determinant M
  rw [wedge,map_sub,map_mul,map_mul] at det
  refine ⟨u,v,?_,?_⟩
  · apply mul_left_cancel₀ det
    linear_combination σ (c P.r)*y-σ UV.V*x
  · apply mul_left_cancel₀ det
    linear_combination σ U*x-σ (c P.x)*y

end
end Three.AngularGap
