import FreedomRates

/-! All six one-variable relations give finitely many full centered
velocity triples above each configuration off a proper algebraic
exceptional set. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Restriction
variable {S : Set Snapshot} {m : Data} {h : ℝ} {ℓ : V ℝ}

def finiteRates (S : Set Snapshot) : Prop :=
  ∃ f : R, f∉positionEquations S ∧
    ∀ q : Triple, eval q.pair f≠0 → Set.Finite {v : Triple | (q,v)∈S}

lemma Freedom.product_out {J : Ideal R} (p : J.IsPrime)
    (b : Idx → R) (k : ∀ i, b i∉J) (U : Finset Idx) : ∏ i∈U, b i∉J := by
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact fun j => p.ne_top (Ideal.eq_top_of_isUnit_mem J j isUnit_one)
  | @insert i s h a =>
    rw [Finset.prod_insert h]
    exact p.mul_notMem (k _) a

set_option maxHeartbeats 500000 in
theorem rates_finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (w : algebraicRates S) : finiteRates S := by
  classical
  choose f g k using w
  choose j v using g
  let a (i) := (f i).coeff (j i)
  refine ⟨∏ i, a i,Freedom.product_out (Tilt.pos_prime s p) a v Finset.univ,?_⟩
  intro q b
  let F (i : Idx) := (f i).map (eval q.pair)
  have n (i) : F i≠0 := by
    intro e
    have z : eval q.pair (a i)=0 := by
      change eval q.pair ((f i).coeff (j i))=0
      rw [←Polynomial.coeff_map]
      change (F i).coeff (j i)=0
      rw [e,Polynomial.coeff_zero]
    apply b
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) z
  let roots (i) : Set ℝ := {x | (F i).IsRoot x}
  have z : Set.Finite {v : Point | ∀ i, v i∈roots i} :=
    Set.Finite.pi' (fun i => Polynomial.finite_setOfPred_isRoot (n i))
  apply (z.image m.body).subset
  intro t h
  change (q,t)∈S at h
  refine ⟨t.pair,?_,m.centered_body (s h).1.2.2⟩
  intro i
  change Polynomial.eval (t.pair i) ((f i).map (eval q.pair))=0
  rw [Polynomial.eval_map]
  exact k i (q,t) h

end
end Three.RealPhase.Data
