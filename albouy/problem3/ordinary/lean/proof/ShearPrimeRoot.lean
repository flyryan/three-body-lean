import ShearPrimeLow

/-! Adjoining a single square root while keeping a second quantity nonsquare. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E} {i j : ℕ}


def inside {S : Subring E} (e : FieldInside S) : Subfield E where
  toSubring := S
  inv_mem' := by
    intro a h
    by_cases i : a=0
    · rw [i,inv_zero];exact S.zero_mem
    obtain ⟨b,k,j⟩ := e a h i
    rwa [inv_eq_of_mul_eq_one_right j]

lemma inside_field (H₀ : Subfield E) : FieldInside H₀.toSubring :=
  fun a i t => ⟨a⁻¹,H₀.inv_mem i,mul_inv_cancel₀ t⟩

lemma square_mem {H₀ : Subfield E} (a : Sq H₀.toSubring (l*l)) : l∈H₀ := by
  obtain ⟨z,t,f⟩ := a
  rw [←pow_two,←pow_two,sq_eq_sq_iff_eq_or_eq_neg] at f
  rcases f with e|e
  · rw [e];exact t
  rw [e];exact H₀.neg_mem t

theorem adjoin [CharZero E] {H₀ : Subfield E} (i : l*l∈H₀) (u : h∈H₀)
    (a : ¬Sq H₀.toSubring h) (b : ¬Sq H₀.toSubring (h*(l*l))) :
    ∃ K : Subfield E, H₀≤K ∧ l∈K ∧ (l∈H₀ → K=H₀) ∧ ¬Sq K.toSubring h := by
  by_cases j : l∈H₀
  · exact ⟨H₀,le_rfl,j,fun _ => rfl,a⟩
  have s : ¬Sq H₀.toSubring (l*l) := mt square_mem j
  have f := inside_field H₀
  have r := SquareClasses.root_field (r:=l) f i s
  exact ⟨inside r,fun _ t => SquareClasses.old_mem i t,root_self i,fun x => (j x).elim,
    fun w => (square_descent f i s u w).elim a b⟩

end
end Three.ShearPrime
