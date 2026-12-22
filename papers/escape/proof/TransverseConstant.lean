import ParityFinal

/-! If all four constant translations fix a Cartesian polynomial, the polynomial is constant. -/
namespace Three.Transverse
noncomputable section
open ZPlane ZPlane.Body
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D A B F : K → K}
    {x r y d z u : K}


open MvPolynomial

lemma constant_polynomial
    (free : ∀ a : Fin 4 → k, ∃ D, Law D ∧ (∀ b, D (ι b)=0) ∧
      (∀ i, D (P.cols i)=ι (a i)) ∧ D (P.table ι p)=0) :
    p=C (constantCoeff p) := by
  let _ : CharZero k := ⟨by
    intro m n e
    have t := congrArg ι e
    rw [map_natCast,map_natCast] at t
    exact Nat.cast_injective t⟩
  let _ : Infinite k := Infinite.of_injective (fun n : ℕ => (n:k)) Nat.cast_injective
  let U := fun i => Set.range fun t : k => P.cols i+ι t
  have inf (i) : (U i).Infinite :=
    Set.infinite_range_of_injective (fun _ _ e => ι.injective (add_left_cancel e))
  have eq : MvPolynomial.map ι p=C (P.table ι p) := by
    apply MvPolynomial.funext_set U inf
    intro v hv
    have ex (i) : ∃ b, P.cols i+ι b=v i := hv i (Set.mem_univ _)
    choose a h using ex
    obtain ⟨G,g,b,e,w⟩ := free a
    obtain ⟨f,m,s,t⟩ := translate g b e p
    have u : G (f.eval 0)=(Polynomial.derivative f).eval 0 := (track g).initial m
    have l := (track g).initial_zero ((track g).der_mem m)
      (u.symm.trans ((congrArg G s).trans w))
    have q : f.eval 1=f.eval 0 := by
      rw [Polynomial.eq_C_of_derivative_eq_zero l,Polynomial.eval_C,Polynomial.eval_C]
    rw [eval_C,eval_map,←funext h]
    exact t.symm.trans (q.trans s)
  have e := congrArg constantCoeff eq
  rw [constantCoeff_map,constantCoeff_C] at e
  apply MvPolynomial.map_injective ι ι.injective
  rw [map_C,eq,e]

lemma prime_moves (h : Prime p)
    (free : ∀ a : Fin 4 → k, ∃ D, Law D ∧ (∀ b, D (ι b)=0) ∧
      (∀ i, D (P.cols i)=ι (a i)) ∧ D (P.table ι p)=0) : False := by
  have e := constant_polynomial free
  have n : constantCoeff p≠0 := fun w => h.ne_zero (e.trans (by rw [w,map_zero]))
  exact h.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr n).map (C : k →+* MvPolynomial (Fin 4) k))

end
end Three.Transverse
