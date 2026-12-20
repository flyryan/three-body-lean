import RadialArc

/-! One nonzero polynomial per edge cuts out all radial readings
away from an explicitly defined exceptional set of side triples. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Restriction

def lengths2 (q : Triple) (e : Edge) := dist q.pair e ^ 2
variable {S : Set Snapshot} {e : Edge}

lemma univariate (a : Relation (four e) S) :
    ∃ f : Polynomial SidePoly, f≠0 ∧
      ∀ r∈S, Polynomial.eval₂ (eval (squares r)) (radial r e) f=0 := by
  obtain ⟨g,n,u⟩ := a
  refine ⟨optionEquivLeft ℝ Edge g,fun k => n ((optionEquivLeft ℝ Edge).injective
    (k.trans (map_zero _).symm)),?_⟩
  intro r i
  have k := encode (RingHom.id ℝ) (squares r) (radial r e) g
  exact k.symm.trans (u r i)

def allowed (S : Set Snapshot) (r : Edge → ℝ) :=
  {v : Edge → ℝ | ∃ t∈S, squares t=r ∧ radial t=v}

attribute [local instance] edgeCount

theorem side_list (a : ∀ e, Relation (four e) S) :
    ∃ b : SidePoly, b≠0 ∧ ∀ x, eval x b≠0 → (allowed S x).Finite := by
  classical
  choose f n u using fun e => univariate (a e)
  let z (e : Edge) := (f e).leadingCoeff
  refine ⟨∏ e, z e,Finset.prod_ne_zero_iff.mpr (fun e _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (n e)),?_⟩
  intro x k
  let F e := (f e).map (eval x)
  have b (e) : F e≠0 := by
    intro h
    have t : eval x (z e)=0 := by
      change eval x ((f e).coeff (f e).natDegree)=0
      rw [←Polynomial.coeff_map]
      change (F e).coeff _=0
      rw [h,Polynomial.coeff_zero]
    apply k
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ e) t
  let roots (i : Edge) : Set ℝ := {y | (F i).IsRoot y}
  have t : Set.Finite {v : Edge → ℝ | ∀ i, v i∈roots i} :=
    Set.Finite.pi' (fun i => Polynomial.finite_setOfPred_isRoot (b i))
  apply t.subset
  rintro _ ⟨r,h,rfl,rfl⟩ i
  change Polynomial.eval (radial r i) ((f i).map (eval (squares r)))=0
  rw [Polynomial.eval_map]
  exact u _ _ h
end
end Three.RealPhase.Data.Radial
