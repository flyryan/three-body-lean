import FreedomPair

/-! One coordinate may be used as an extra input at relative
height five. All the exceptional polynomials live in the ordinary
position variables and that one scalar. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction
variable {P : Ideal Cartesian}

lemma sample_coeff (p : P.IsPrime) (k : (base P).height+5≤P.height)
    {i} (u : ¬constrains P i) (j : Idx) :
    ∃ (f : Polynomial (Polynomial R)) (d : ℕ), pair i j f∈P ∧ scalar i (f.coeff d)∉P := by
  by_cases e : i=j
  · subst j
    refine ⟨Polynomial.X-Polynomial.C Polynomial.X,1,?_,?_⟩
    · rw [map_sub,scan_y,scan_x,sub_self];exact P.zero_mem
    simp
    exact fun a => p.ne_top (Ideal.eq_top_of_isUnit_mem P a isUnit_one)
  obtain ⟨f,b,a⟩ := two p k e
  obtain ⟨d,g⟩ := survives u b
  exact ⟨f,d,a,g⟩

def readOne (q : Triple) (x : ℝ) := Polynomial.eval₂RingHom (eval q.pair) x

lemma read_scalar (i : Idx) (r : Snapshot) :
    (eval₂Hom (eval r.1.pair) r.2.pair).comp (scalar i)=readOne r.1 (r.2.pair i) :=
  RingHom.ext fun f => at_snapshot f i r

lemma read_both (i j : Idx) (f : Polynomial (Polynomial R)) (r : Snapshot) :
    eval₂Hom (eval r.1.pair) r.2.pair (pair i j f)=
      Polynomial.eval (r.2.pair j) (f.map (readOne r.1 (r.2.pair i))) := by
  change eval₂Hom _ _ (Polynomial.eval₂ (scalar i) (X j) f)=_
  rw [Polynomial.hom_eval₂,read_scalar,eval₂Hom_X',Polynomial.eval_map]

lemma produce (p : P.IsPrime) (i : Idx) {a : Idx → Polynomial R}
    (d : ∀ j, scalar i (a j)∉P) (s : Finset Idx) :
    scalar i (∏ j∈s, a j)∉P := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,map_one]
    exact fun b => p.ne_top (Ideal.eq_top_of_isUnit_mem P b isUnit_one)
  | @insert j u e b =>
    rw [Finset.prod_insert e,map_mul]
    exact p.mul_notMem (d j) b

end
end Three.RealPhase.Data.Freedom
