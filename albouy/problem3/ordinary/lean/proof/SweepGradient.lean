import SweepSpecialize

/-! A proper polynomial condition on plane directions has an equation
whose gradient does not vanish identically on the cone. -/
namespace Three.RealPhase.Data.Directions
noncomputable section
open MvPolynomial Restriction

def grad (f : Normals) : V Normals := fun i => pderiv i f

lemma constant {R : Type*} [Field R] [CharZero R] {p : MvPolynomial (Fin 3) R}
    (h : ∀ i, pderiv i p=0) : p=C (p.coeff 0) := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m=0
  · simp [hm]
  have ex : ∃ i, m i≠0 := by
    by_contra! e
    exact hm (Finsupp.ext e)
  obtain ⟨i,ne⟩ := ex
  have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
  let d := m-Finsupp.single i 1
  have e : d+Finsupp.single i 1=m := tsub_add_cancel_of_le le
  have a := congrArg (fun q : MvPolynomial (Fin 3) R => q.coeff d) (h i)
  simp only [coeff_pderiv,e] at a
  have nz : (d i:R)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero (d i))
  have z := (mul_eq_zero.mp (show p.coeff m*((d i:R)+1)=0 by simpa using a)).resolve_right nz
  simpa [coeff_C,hm,Ne.symm hm] using z

lemma regular_eq (B : Set Normals)
    (c : ∀ a, C a∈B → a=0) (v : ∃ f∈B, f≠0) :
    ∃ f∈B, ∃ i, grad f i∉B := by
  classical
  let L (n : ℕ) := ∃ f∈B, f≠0 ∧ f.totalDegree=n
  have some : ∃ n, L n := by obtain ⟨f,k,p⟩ := v;exact ⟨_,f,k,p,rfl⟩
  obtain ⟨f,k,p,l⟩ := Nat.find_spec some
  refine ⟨f,k,?_⟩
  by_contra! u
  have h (i) : pderiv i f=0 := by
    by_contra n
    have z := Nat.find_min' some (show L (pderiv i f).totalDegree from ⟨_,u i,n,rfl⟩)
    have d := deg_pderiv i f
    have y : f.totalDegree=0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp y,pderiv_C] at n
    exact n rfl
  have w := constant h
  rw [w] at k
  exact p (w.trans (by rw [c _ k,map_zero]))

variable {E : Type} [CommRing E] {φ : Normals →+* E}

lemma chain {D : Normals → E} (d : Rule φ D) (k : ∀ r, D (C r)=0) (f : Normals) :
    D f=(D ∘ X) ⋆₃ (φ ∘ grad f) := by
  have e (i) : φ ∘ grad (X i)=unit i := by
    funext j
    by_cases h : i=j
    · simp [grad,unit,h]
    simp [grad,unit,h,pderiv_X_of_ne h]
  induction f using MvPolynomial.induction_on with
  | C t => simp [grad,dot3,k]
  | add f g u v => rw [d.add,u,v];simp only [dot3,Function.comp_apply,grad,map_add];ring
  | mul_X f i u =>
    have r : φ ∘ grad (f*X i)=φ (X i) • (φ ∘ grad f)+φ f • (φ ∘ grad (X i)) := by
      funext j
      simp only [Function.comp_apply,grad,pderiv_mul,map_add,map_mul,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
      ring
    rw [d.mul,u,r,e,dot_add,dot_mul,dot_mul,dot_unit,Function.comp_apply];ring

end
end Three.RealPhase.Data.Directions
