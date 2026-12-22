import RateFiniteRemove

/-! On the real algebraic locus, generic finiteness forces algebraic velocity coordinates. -/
namespace Three.RateFinite
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology BoundaryFocus RateModel
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


theorem equations (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S)
    (w : finiteRates S) : algebraicRates S := by
  obtain ⟨f,k,g⟩:=w
  obtain ⟨F,e⟩:=present u a
  intro i
  obtain ⟨p,v,z⟩:=BoundaryQuotient.finite _ (proper k) F (RateInput.rate i)
  refine restore v ?_
  intro r b
  have t := z (eval r.1.pair) (below b)
  rw [e r.1 (u r b.1).2.1] at t
  exact t ((g r.1 b.2).image (fun v : Triple=>v.pair i)) _ ⟨r.2,b.1,rfl⟩

theorem iff_equations (k : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : m.algebraicOnEnergy h S) : finiteRates S ↔ algebraicRates S :=
  ⟨equations (fun _ v=>(k v).1) a,rates_finite k p⟩

theorem iff_height (k : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : m.algebraicOnEnergy h S) :
    finiteRates S ↔ (cartEquations S).height=(positionEquations S).height+6 :=
  (iff_equations k p a).trans (rates_iff p).symm

end
end Three.RateFinite
