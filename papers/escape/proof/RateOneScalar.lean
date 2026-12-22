import RateFiniteFinal

/-! Generic finiteness of a single velocity reading needs no primality. -/
namespace Three.RateOne
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology BoundaryFocus RateModel
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def finiteReading (S : Set Snapshot) (i : Idx) : Prop :=
  ∃ f : R, f∉positionEquations S ∧
    ∀ q : Triple,eval q.pair f≠0 → (readings S q i).Finite

theorem scalar {i : Idx} (e : rateEquation S i) : finiteReading S i := by
  obtain ⟨p,⟨j,hj⟩,r⟩ := e
  refine ⟨p.coeff j,hj,fun q k=>?_⟩
  have ne : p.map (eval q.pair)≠0 := by
    intro f
    apply k
    rw [←Polynomial.coeff_map,f,Polynomial.coeff_zero]
  apply (Polynomial.finite_setOfPred_isRoot ne).subset
  rintro _ ⟨v,g,rfl⟩
  change Polynomial.eval (v.pair i) (p.map (eval q.pair))=0
  rw [Polynomial.eval_map]
  exact r (q,v) g

theorem single (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S) (i : Idx) :
    finiteReading S i ↔ rateEquation S i := by
  refine ⟨?_,scalar⟩
  rintro ⟨f,w,j⟩
  obtain ⟨F,l⟩ := present u a
  obtain ⟨p,k,e⟩ := BoundaryQuotient.finite _ (RateFinite.proper w) F (RateInput.rate i)
  refine RateFinite.restore k ?_
  intro r b
  have g:=e (eval r.1.pair) (RateFinite.below b)
  rw [l r.1 (u r b.1).2.1] at g
  exact g (j r.1 b.2) _ ⟨r.2,b.1,rfl⟩

end
end Three.RateOne
