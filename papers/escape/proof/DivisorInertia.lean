import DivisorSimple

/-! The moment of inertia is a unit at every binary divisor. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable [CharZero K] (M : P.Model ι.range) (h : Prime p)
include M h


lemma parameter : Branch.Parameter (ringAt ι P.cols h) (P.table ι p) := by
  let _ : CharZero k := ⟨by
    intro a b e
    have t := congrArg ι e
    rw [map_natCast,map_natCast] at t
    exact Nat.cast_injective t⟩
  exact Branch.from_prime C M.table_injective h

omit [CharZero K] M in
lemma inertial : P.inertia∈ringAt ι P.cols h := by
  have u (i) := (col ι P.cols i).mem h
  exact Subring.add_mem _ (Subring.mul_mem _ (u 0) (u 2))
    (Subring.mul_mem _ (u 1) (u 3))

lemma inertia_unit (r : (P.q i)⁻¹∉ringAt ι P.cols h) :
    P.inertia⁻¹∈ringAt ι P.cols h := by
  let R := ringAt ι P.cols h
  have z := (Locus.dichotomy M.table_injective h (inertial (P:=P) (ι:=ι) h))
  apply z.resolve_right
  intro b
  have a : P.dot i i∈R := R.add_mem (R.mul_mem (value _ _ h (M.a i)) (value _ _ h (M.a i)))
    (R.mul_mem (value _ _ h (M.b i)) (value _ _ h (M.b i)))
  have v : LogPole.Multiple R (P.table ι p) (P.q i) :=
    (Locus.dichotomy M.table_injective h (side M h i)).resolve_left r
  have y : P.inertia*P.dot i i-P.q i=P.Jξ i*P.Jη i := by
    rw [M.sq]
    unfold inertia dot ξ η Jξ Jη
    ring
  have e := (b.times a).minus v
  rw [y] at e
  have u := (separate M h r).2
  apply (parameter M h).no _ (mul_ne_zero (M.good.jx i) (M.good.jy i)) e
  rw [mul_inv]
  exact R.mul_mem u.1 u.2

end
end Three.Divisor
