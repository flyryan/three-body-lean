import HorizonDistance

/-! Every position-field denominator can be cleared by a power of the reciprocal parameter. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}
variable [CharZero K] (M : P.Model ι.range)
include M


lemma below : localAt P ι ≤ M.cart := by
  rw [←field M]
  exact Locus.atPrime_cart (injective M) prime_X

lemma denom (x : K) (m : x∈M.cart) : LogPole.Clears (localAt P ι) P.x⁻¹ x := by
  rw [←field M] at m
  have e : tableAt P ι (X 0)=P.x⁻¹ := eval₂Hom_X' ι (view P) 0
  rw [←e]
  exact Locus.clear (injective M) prime_X m

lemma clears : ∀ x, LogPole.Clears (fieldAt P ι) P.x⁻¹ x := by
  have a : P.x⁻¹∈fieldAt P ι := Branch.base _ _ (reciprocal_parameter M).mem
  apply Branch.span_denominators (M.generated M.inside) M.inside.field M.indep a
  · intro x m
    obtain ⟨n,k⟩ := denom M x m
    exact ⟨n,Branch.base _ _ k⟩
  · intro i
    exact ⟨1,by rw [pow_one];exact cover_root _ _ i⟩

variable {σ : Fin 3 → K →+* K} (s : Branch.Roots M.cart P.ρ σ)
include s

lemma action : Branch.Roots (localAt P ι) (radii P) σ := by
  have n := unit M
  have fixed (i) : σ i P.x⁻¹=P.x⁻¹ := by rw [map_inv₀,s.fix _ _ M.inside.x]
  refine ⟨n.sq,n.ne,fun i x m => s.fix _ _ (below M m),?_,?_⟩
  · intro i
    rw [radii,farRoots,map_mul,fixed,s.neg,mul_neg]
  · intro i j l
    rw [radii,farRoots,map_mul,fixed,s.other i j l]

lemma parameter : Branch.Parameter (fieldAt P ι) P.x⁻¹ :=
  Branch.unbranched (action M s) (reciprocal_parameter M) (fun j _ => (unit M).inv j)

end
end Three.Horizon
