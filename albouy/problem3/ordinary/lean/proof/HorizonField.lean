import HorizonCoordinates

/-! The reciprocal chart describes the same rational function field. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}


lemma invert (h : FieldInside T) (k : x∈T) : x⁻¹∈T := by
  by_cases e : x=0
  · rw [e,inv_zero];exact T.zero_mem
  obtain ⟨b,m,r⟩ := h x k e
  rw [inv_eq_of_mul_eq_one_right r]
  exact m

lemma fraction_le (j : Function.Injective (eval₂Hom ι v)) (h : FieldInside T)
    (m : ι.range≤T) (r : ∀ i, v i∈T) :
    (fraction j).range≤T := by
  have a (p : MvPolynomial (Fin 4) k) : eval₂Hom ι v p∈T := by
    induction p using MvPolynomial.induction_on with
    | C u => rw [eval₂Hom_C];exact m ⟨u,rfl⟩
    | add f g u w => rw [map_add];exact T.add_mem u w
    | mul_X f i u => rw [map_mul,eval₂Hom_X'];exact T.mul_mem u (r i)
  intro x z
  obtain ⟨p,q,n,w⟩ := Locus.represent j z
  have u := T.mul_mem (a p) (invert h (a q))
  rwa [←w,mul_inv_cancel_right₀ ((map_ne_zero_iff _ j).mpr n)] at u

variable [CharZero K] (M : P.Model ι.range)
include M

lemma field : (fraction (injective M)).range=M.cart := by
  let T := (fraction (injective M)).range
  have a := M.inside
  have j : P.x⁻¹∈M.cart := invert a.field a.x
  have p (i) : P.cols i∈M.cart := by
    fin_cases i
    · exact a.x
    · exact a.r
    · exact a.y
    · exact a.d
  have k (i) : view P i∈M.cart := by
    unfold view reciprocal
    split
    · exact j
    · exact M.cart.mul_mem j (p i)
  apply le_antisymm (fraction_le (injective M) a.field a.sub k)
  have c (i) : view P i∈T :=
    ⟨_,(fraction.of (injective M) (X i)).trans (eval₂Hom_X' ι (view P) i)⟩
  have b : FieldInside T := field_image _
  have x : P.x∈T := by
    simpa only [inv_inv] using invert b (show P.x⁻¹∈T from c 0)
  have u {y} (m : P.x⁻¹*y∈T) : y∈T := by
    simpa only [mul_inv_cancel_left₀ M.good.xx] using T.mul_mem x m
  apply M.least
  refine ⟨?_,x,u (c 1),u (c 2),u (c 3),b⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,(fraction.of (injective M) (C w)).trans (eval₂Hom_C _ _ w)⟩

end
end Three.Horizon
