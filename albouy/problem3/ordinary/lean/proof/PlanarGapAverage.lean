import TransferFinal

/-! The projection onto exactly the three signs present in the potential and the force. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {E : Type*} [Field E] {σ : Fin 3 → E →+* E} {x y t : E} {D : E → E}
    {ρ : Fin 3 → E} {K : Type*} [Field K] {φ : K[X] →+* E}


def average (σ : Fin 3 → E →+* E) (x : E) := tri (fun i => part σ i x)/8

lemma add (σ : Fin 3 → E →+* E) (x y : E) :
    average σ (x+y)=average σ x+average σ y := by
  simp only [average,tri,Parity.plus]
  ring

lemma invisible (h : ∀ i, part σ i x=0) : average σ x=0 := by
  simp [average,tri,h]

lemma exact_sign [CharZero E] {i : Fin 3} (h : signed σ i x) : average σ x=x := by
  fin_cases i <;> norm_num [average,tri,pass h]

lemma divides (h : ∀ i, part σ i x=0) (v : fixed σ y) :
    average σ (x/y)=0 := by
  have r : fixed σ y⁻¹ := fun i => by rw [map_inv₀,v i]
  apply invisible
  intro i
  rw [div_eq_mul_inv,mul_comm,times i _ r,h,mul_zero]

variable (A : Action φ D t ρ)
include A

lemma closed (h : Regular φ t x) : Regular φ t (average A.σ x) := by
  obtain ⟨n,v⟩ := h
  have u : fixed A.σ (t^n) := fun i => by rw [map_pow,A.preserve A.dt]
  have w (i : Fin 3) : t^n*part A.σ i x∈φ.range := by
    rw [←times i _ u]
    exact Parity.kept A.keep v i
  have a : (8:E)⁻¹∈φ.range := ⟨C (8:K)⁻¹,by
    rw [←RingHom.comp_apply,map_inv₀,map_ofNat]⟩
  refine ⟨n,?_⟩
  rw [average,tri,div_eq_mul_inv,←mul_assoc,mul_add,mul_add]
  exact φ.range.mul_mem (φ.range.add_mem (φ.range.add_mem (w 0) (w 1)) (w 2)) a

lemma along [CharZero E] (x : E) : D (average A.σ x)=average A.σ (D x) := by
  have n : (8:E)≠0 := by norm_num
  have e : D 8=0 := by simpa using nat_fixed A.law 8
  have r (i) : D (part A.σ i x)=part A.σ i (D x) :=
    Parity.diff A.law (fun j y => (A.move j y).symm) i x
  unfold average tri
  apply Primitive.quotient A.law n e
  rw [A.law.add,A.law.add,r,r,r,div_mul_cancel₀ _ n]

end
end Three.PlanarGap
