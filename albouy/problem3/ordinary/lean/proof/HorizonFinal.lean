import HorizonAbove

/-! No pole at infinity of the weighted cofactor or its products with the distances. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}
variable [CharZero K] (M : P.Model ι.range)
include M


theorem at_infinity (l : Coefficient P ι.range x) : x*P.x∈fieldAt P ι := by
  obtain ⟨σ,s⟩ := signs M
  obtain ⟨D,w,f,a,d,n,e⟩ := l
  exact Charted.at_infinity M.toConstants d n e (position M) (parameter M s)
    (clears M) (unit M)

theorem distance_bounds (l : Coefficient P ι.range x) (i : Fin 3) :
    P.ρ i*x∈fieldAt P ι := by
  have a := (fieldAt P ι).mul_mem (cover_root _ (radii P) i) (at_infinity M l)
  rw [radii,farRoots,mul_mul_mul_comm,show P.x⁻¹*x*(P.ρ i*P.x)=
    P.ρ i*x*(P.x*P.x⁻¹) by ring,mul_inv_cancel₀ M.good.xx,mul_one] at a
  exact a

theorem constant {σ : Fin 3 → K →+* K} (s : Branch.Roots M.cart P.ρ σ)
    (k : x∈(P.table ι).range) (m : x∈fieldAt P ι) (l : ∀ i, σ i x=x) : x∈ι.range :=
  only_constants M k (Branch.descend (action M s) m l)

end
end Three.Horizon
