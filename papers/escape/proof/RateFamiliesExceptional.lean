import RateDatesFinal

/-! A position test guaranteeing finite velocities vanishes on the whole motion whenever one rate is transcendental. -/
namespace Three.RateFamilies
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth RateChoice RateHull
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {s t : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {i : Idx} {f : CartesianRing}


variable (c : m.CartesianMotion I p w) (j : s∈I)
include c j

theorem exceptional (u : ¬algebraicRates (Trace.arc I p w))
    (a : m.algebraicOnEnergy h S) (e : Trace.arc I p w ⊆ S)
    {g : R} (k : ∀ q : Triple,eval q.pair g≠0 → (fibre S q).Finite) :
    g∈positionEquations (Trace.arc I p w) := by
  have v:=Trace.valid c _ (Trace.holds j)
  have l : (p s,w s)∈m.shell (m.energy (p s) (w s)) (m.angular (p s) (w s)) :=
    ⟨v,rfl,rfl⟩
  by_contra y
  rw [(Trace.same_equations c j).2] at y
  have t := includes c j a e
  have r : finiteRates (Trace.hull m (p s,w s)) :=
    ⟨g,y,fun q z=>(k q z).subset fun _ b=>t b⟩
  have d:= RateFinite.equations (m:=m) (S:=Trace.hull m (p s,w s)) (fun _ b=>b.1) (Trace.closed l) r
  exact u (fun i=>RateHull.restrict c j (d i))

theorem contains (a : m.Persists S) (b : (p s,w s)∈S) : Trace.arc I p w ⊆ S := by
  rintro _ ⟨t,h,rfl⟩
  exact a c j h b

end
end Three.RateFamilies
