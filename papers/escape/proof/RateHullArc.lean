import RateChoiceFinal

/-! Every real algebraic family on the level that contains the arc contains its hull. -/
namespace Three.RateHull
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth RateChoice 
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {s t : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {i : Idx} {f : CartesianRing}


variable (c : m.CartesianMotion I p w) (j : s∈I)
include c j

theorem includes (a : m.algebraicOnEnergy h S) (b : Trace.arc I p w ⊆ S) :
    Trace.hull m (p s,w s) ⊆ S := by
  obtain ⟨N,g,y⟩:=a
  have v := Trace.valid c _ (Trace.holds j)
  have l : (p s,w s)∈m.shell h (m.angular (p s) (w s)) :=
    ⟨v,((y _ v).mp (b (Trace.holds j))).1,rfl⟩
  intro r u
  apply (y r u.1).mpr
  refine ⟨(Trace.level l u).2.1,fun k=>?_⟩
  have e : g k∈cartEquations (Trace.arc I p w) :=
    fun x t=>((y x (Trace.valid c x t)).mp (b t)).2 k
  rw [(Trace.same_equations c j).1] at e
  exact e r u

lemma restrict (e : rateEquation (Trace.hull m (p s,w s)) i) :
    rateEquation (Trace.arc I p w) i := by
  obtain ⟨g,k,u⟩:=e
  rw [←(Trace.same_equations c j).2] at k
  exact ⟨g,k,fun _ a=>u _ (Trace.contains_arc c j a)⟩

end
end Three.RateHull
