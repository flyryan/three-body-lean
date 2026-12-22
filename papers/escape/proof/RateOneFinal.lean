import RateOneScalar

/-! Combine the six readings using only the position ideal. -/
namespace Three.RateOne
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology BoundaryFocus RateModel
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


lemma components (u : ∀ r∈S,m.Centered r.2) (q : Triple)
    (b : ∀ i,(readings S q i).Finite) : (fibre S q).Finite := by
  have k : Set.Finite {v : Point | ∀ i,v i∈readings S q i} := Set.Finite.pi' b
  apply (k.image m.body).subset
  intro v hv
  exact ⟨v.pair,fun _=>⟨v,hv,rfl⟩,m.centered_body (u (q,v) hv)⟩

theorem combine (u : ∀ r∈S,m.Centered r.2) (p : (positionEquations S).IsPrime)
    (w : ∀ i,finiteReading S i) : finiteRates S := by
  classical
  choose a k y using w
  refine ⟨∏ i, a i,Freedom.product_out p a k Finset.univ,?_⟩
  intro q e
  apply components u
  intro i
  refine y i q fun b=>e ?_
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) b

theorem simultaneous (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S)
    (p : (positionEquations S).IsPrime) : finiteRates S ↔ algebraicRates S :=
  ⟨RateFinite.equations u a,fun z=>combine (fun r e=>(u r e).2.2) p
    (fun i=>scalar (z i))⟩

end
end Three.RateOne
