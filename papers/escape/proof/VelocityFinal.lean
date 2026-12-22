import VelocityAlgebraic
import PlaneClassification

/-! No single relation in the two remaining velocity variables.
For the algebraic alternative all four velocity values are frozen
for every derivative that fixes the position field. -/
namespace Three.ZPlane.Body
noncomputable section
open UV
variable {k K E : Type*} [Field k] [Field K] [Field E] [CharZero K]
  {P : Body K} {ι : k →+* K} {σ : UV K →+* E} {F : E → E}

theorem Solution.velocities (M : P.Model ι.range) (s : P.Solution ι.range σ F) :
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
  have w := s.determinant M
  rw [wedge,map_sub,map_mul,map_mul] at w
  refine ⟨u,v,?_,?_⟩
  · apply mul_left_cancel₀ w
    linear_combination σ (c P.r)*y-σ UV.V*x
  · apply mul_left_cancel₀ w
    linear_combination σ U*x-σ (c P.x)*y

omit [CharZero K] in
/-- Conversely any two infinitesimal changes of the plus velocities
are simultaneously attainable when that polynomial map is injective. -/
theorem independent_changes [CharZero E] (h : Function.Injective σ) (u v : E) :
    ∃ Z, Law Z ∧ (∀ a : K, Z (σ (c a))=0) ∧ Z (σ U)=u ∧ Z (σ UV.V)=v := by
  have x : Rule σ (fun p => σ (MvPolynomial.pderiv 0 p)) := (variable_law 0).post σ
  have y : Rule σ (fun p => σ (MvPolynomial.pderiv 1 p)) := (variable_law 1).post σ
  obtain ⟨Z,d,r⟩ := extend_rule h ((x.scale u).plus (y.scale v))
  refine ⟨Z,d,?_,?_,?_⟩
  · intro a;simp [r,c]
  · simp [r,U,MvPolynomial.pderiv_X_of_ne (show (0:Fin 2)≠1 by decide)]
  · simp [r,UV.V,MvPolynomial.pderiv_X_of_ne (show (1:Fin 2)≠0 by decide)]

end
end Three.ZPlane.Body
