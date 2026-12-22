import TraceLocus

/-! An active one-parameter symmetry lowers the height by exactly one,
at all heights where the infinitesimal separation test is available. -/
namespace Three.RealPhase.Data.Sweep
noncomputable section
open Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P Q I : Ideal Phase} {D : Phase → Phase}
  {f : Phase} (s : m.Sweep h ℓ D P)
include s

lemma via_slice (a : f∈I) (b : D f∉P) (q : Q.IsPrime) (l : I≤Q) (u : Q≤P)
    (n : ℕ) (e : (core s.change.law Q).height ≤ ↑n) :
    (Q.map (Ideal.Quotient.mk I)).height ≤ ↑n := by
  let := phase_noetherian
  induction n using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    have : (Q.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker];exact l)
    apply Ideal.height_le_iff.mpr
    intro W w r
    let B := W.comap (Ideal.Quotient.mk I)
    have j : B.IsPrime := Ideal.comap_isPrime _ _
    have z : B.map (Ideal.Quotient.mk I)=W :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective W
    have t : I≤B := by
      intro x v
      exact Ideal.mem_comap.mpr (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr v];exact W.zero_mem)
    have k : B<Q := by
      refine lt_of_le_not_ge (fun _ v => (Ideal.mem_quotient_iff_mem l).mp
        (r.le (Ideal.mem_comap.mp v))) (fun y => r.not_ge ?_)
      exact (Ideal.map_mono y).trans z.le
    have d : B≤P := k.le.trans u
    have y : ¬Maintains D B := fun g => b (d (g _ (t a)))
    have c := strict sc s.change.law j k (s.rank B j d y)
    have j' := core_prime sc s.change.law j
    have q' := core_prime sc s.change.law q
    have v := Ideal.height_le_iff.mp e _ j' c
    have g := ENat.natCast_toNat (Ideal.height_ne_top j'.ne_top)
    rw [←z]
    exact (ih _ (Nat.cast_lt (α:=ℕ∞) |>.mp (g.trans_lt v)) j t d g.ge).trans_lt (g.trans_lt v)

theorem height (p : P.IsPrime) (w : ¬Maintains D P) :
    P.height = (core s.change.law P).height+1 := by
  let := phase_noetherian
  unfold Maintains at w
  push Not at w
  obtain ⟨f,a,b⟩ := w
  have q := core_prime sc s.change.law p
  refine le_antisymm ?_ (Ideal.height_add_one_le_of_lt_of_isPrime
    (proper_core s.change.law a b))
  let : Algebra (Polynomial ℝ) Phase := (Polynomial.eval₂RingHom sc f).toAlgebra
  let J := P.under (Polynomial ℝ)
  let I := J.map (algebraMap (Polynomial ℝ) Phase)
  have j : J.IsPrime := Ideal.comap_isPrime _ _
  have l : I≤P := Ideal.map_comap_le
  have x : algebraMap (Polynomial ℝ) Phase Polynomial.X=f := Polynomial.eval₂_X sc f
  have i : f∈I := x ▸ Ideal.mem_map_of_mem _ (show Polynomial.X∈J from
    Ideal.mem_comap.mpr (x.symm ▸ a))
  have t : J.height≤1 := by
    have k := Ideal.height_le_ringKrullDim_of_isPrime (I:=J)
    rw [Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add] at k
    exact WithBot.coe_le_coe.mp k
  have g := ENat.natCast_toNat (Ideal.height_ne_top q.ne_top)
  have v := s.via_slice i b p l le_rfl _ g.ge
  rw [add_comm]
  exact (Ideal.height_le_height_add_of_liesOver J P).trans (add_le_add t (v.trans g.le))

end
end Three.RealPhase.Data.Sweep
