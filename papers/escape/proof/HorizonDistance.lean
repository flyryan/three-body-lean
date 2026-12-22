import HorizonRegular

/-! The scaled distances are units at infinity. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}


abbrev radii (P : Body K) := farRoots P P.x⁻¹
abbrev fieldAt (P : Body K) (ι : k →+* K) := cover (localAt P ι) (radii P)

variable [CharZero K] (M : P.Model ι.range)
include M

omit [CharZero K] in
lemma distance (i) : radii P i*radii P i∈without ι (view P) := by
  let H := without ι (view P)
  have m := constants ι (view P) (M.a i)
  have n := constants ι (view P) (M.b i)
  have v : P.x⁻¹*P.ξ i∈H := by
    rw [ξ,mul_add,mul_left_comm _ (P.a _),mul_left_comm _ (P.b _)]
    exact H.add_mem (H.mul_mem m (ratios M 0)) (H.mul_mem n (ratios M 1))
  have u : P.x⁻¹*P.η i∈H := by
    rw [η,mul_add,mul_left_comm _ (P.a _),mul_left_comm _ (P.b _)]
    exact H.add_mem (H.mul_mem m (ratios M 2)) (H.mul_mem n (ratios M 3))
  rw [radii,farRoots,mul_mul_mul_comm,←show P.q i=P.ρ i*P.ρ i from rfl,M.sq,
    mul_mul_mul_comm]
  exact H.mul_mem v u

lemma unit : UnitsAt (localAt P ι) (radii P) :=
  ⟨fun i => without_le ι (view P) (distance M i),
    fun i => mul_ne_zero (inv_ne_zero M.good.xx) (M.good.nr i),
    fun i => without_inv (injective M) _ (distance M i)⟩

lemma position : Far P ι.range (localAt P ι) P.x⁻¹ :=
  ⟨fun _ l => Divisor.value ι (view P) prime_X l,inv_mul_cancel₀ M.good.xx,
    fun i => (col ι (view P) i).mem _,prime_source (injective M) _⟩

end
end Three.Horizon
