import RateWidthCoordinates

/-! A transcendental scalar velocity reading ranges over an interval off one Cartesian equation. -/
namespace Three.RateWidth
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel BoundaryFocus
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


theorem interval (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S)
    (w : S.Nonempty) {i : Idx} (e : ¬rateEquation S i) :
    ∃ g : CartesianRing, g∉cartEquations S ∧
      ∀ r∈S,eval (cartVars r) g≠0 → wide S i r := by
  obtain ⟨f,j⟩ := present u a
  obtain ⟨p,c,t⟩ := BoundaryQuotient.relative _ (proper w) f (RateInput.rate i)
  refine ⟨polynomial i p,?_,?_⟩
  · intro k
    exact e ⟨p,c,fun r b=> (formula i p r).symm.trans (k r b)⟩
  intro r b l
  have v := u r b
  have k := t (eval r.1.pair) (RateFinite.below b)
  have z := RateOval.readings_compact u a v.1 v.2.1 i
  rw [j _ v.2.1,z.isClosed.closure_eq] at k
  rw [formula] at l
  exact mem_interior_iff_mem_nhds.mp ((k (r.2.pair i) ⟨r.2,b,rfl⟩).resolve_left l)

theorem exclusive (k : (cartEquations S).IsPrime) {i : Idx} (e : rateEquation S i)
    {g : CartesianRing} (d : g∉cartEquations S)
    (p : ∀ r∈S,eval (cartVars r) g≠0 → wide S i r) : False := by
  obtain ⟨f,l,w⟩ := RateOne.scalar e
  have v (r : Snapshot) : eval (cartVars r) (polynomial i (Polynomial.C f))=eval r.1.pair f := by
    rw [formula,Polynomial.eval₂_C]
  have n : polynomial i (Polynomial.C f) ∉cartEquations S := by
    intro j
    exact l fun r b=>(v r).symm.trans (j r b)
  apply k.mul_notMem d n
  intro r b
  rw [map_mul,v]
  by_cases a : eval (cartVars r) g=0
  · rw [a,zero_mul]
  by_cases y : eval r.1.pair f=0
  · rw [y,mul_zero]
  exact (infinite_of_mem_nhds (r.2.pair i) (p r b a) (w r.1 y)).elim

end
end Three.RateWidth
