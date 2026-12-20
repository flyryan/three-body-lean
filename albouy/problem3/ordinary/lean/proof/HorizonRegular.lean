import HorizonField

/-! A Cartesian polynomial regular at this single divisor at infinity is constant. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}
variable [CharZero K] (M : P.Model ι.range)
include M


lemma reciprocal_parameter : Branch.Parameter (localAt P ι) P.x⁻¹ := by
  let _ : CharZero k := ⟨by
    intro a b e
    have r := congrArg ι e
    rw [map_natCast,map_natCast] at r
    exact Nat.cast_injective r⟩
  have h : tableAt P ι (X 0)=P.x⁻¹ := eval₂Hom_X' ι (view P) 0
  rw [←h]
  exact Branch.from_prime C (injective M) prime_X

omit [CharZero K] in
lemma ratios (i : Fin 4) : P.x⁻¹*P.cols i∈without ι (view P) := by
  by_cases l : i=0
  · subst i
    change P.x⁻¹*P.x∈_
    rw [inv_mul_cancel₀ M.good.xx]
    exact Subring.one_mem _
  · have a := ratio (v:=view P) ι l
    rwa [show view P i=P.x⁻¹*P.cols i by rw [view,reciprocal,ite_eq_right l]] at a

theorem only_constants (k : x∈(P.table ι).range) (l : x∈localAt P ι) : x∈ι.range := by
  obtain ⟨p,rfl⟩ := k
  obtain ⟨a,j,n,y,m,e⟩ := powers (constants ι (view P)) (ratios M) M.good.xx p
  have a₁ := without_le ι (view P) (constants ι (view P) j)
  have t := reciprocal_parameter M
  change P.table ι p=_ at e
  have z := (localAt P ι).sub_mem l a₁
  rw [e,add_sub_cancel_left] at z
  have n₁ : P.x∉localAt P ι := by simpa only [inv_inv] using t.missing
  rw [e,vanish (without_le ι (view P)) (without_inv (injective M)) t.mem n₁ m z,
    mul_zero,add_zero]
  exact j

end
end Three.Horizon
