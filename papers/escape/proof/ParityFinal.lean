import ParityPrimes

/-! A rational primitive in a transverse direction removes every remaining pole. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}
variable {k : Type*} [Field k] [CharZero K] {ι : k →+* K}
    (M : P.Model ι.range) (s : Branch.Roots M.cart P.ρ σ)
include M s
variable (l : Coefficient P ι.range x)
include l


theorem criterion (i : Fin 3)
    (q : ∀ p : MvPolynomial (Fin 4) k, ∀ h : Prime p, (P.q i)⁻¹∈ringAt ι P.cols h →
      ∃ (D : K → K) (u b : K) (a : MvPolynomial (Fin 4) k), Law D ∧
      (∀ v, D (P.table ι v)∈ringAt ι P.cols h) ∧ D (P.table ι p)=P.table ι a ∧
      (¬p∣a) ∧ u∈M.cart ∧ b∈ringAt ι P.cols h ∧
      D u=component P σ i x+b*u) :
    component P σ i x∈ι.range := by
  let _ : CharZero k := ⟨by
    intro a b e
    have t := congrArg ι e
    rw [map_natCast,map_natCast] at t
    exact Nat.cast_injective t⟩
  apply Horizon.only_constants M _ (at_infinity M s l i)
  apply Locus.criterion MvPolynomial.C M.table_injective (belongs M s i x)
  intro p h
  by_cases w : (P.q i)⁻¹∈ringAt ι P.cols h
  · exact Or.inr ⟨bound M s l h i,q p h w⟩
  · exact Or.inl (at_side M s l h w)

end
end Three.Parity
