import RateHullArc

/-! One polynomial works simultaneously for all real algebraic families containing the motion. -/
namespace Three.RateHull
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth RateChoice 
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {s t : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {i : Idx} {f : CartesianRing}


def every (p w : ℝ→Triple) (I : Set ℝ) (m : Data) (i : Idx) (t : ℝ) :=
  ∀ (h : ℝ) (S : Set Snapshot),m.algebraicOnEnergy h S → Trace.arc I p w ⊆ S →
    wide S i (p t,w t)

theorem cut (c : m.CartesianMotion I p w) (j : s∈I)
    (k : ¬rateEquation (Trace.arc I p w) i) :
    ∃ f : CartesianRing,f∉cartEquations (Trace.arc I p w) ∧
      ∀ t∈I,eval (cartVars (p t,w t)) f≠0 → every p w I m i t := by
  have v := Trace.valid c _ (Trace.holds j)
  have l : (p s,w s)∈m.shell (m.energy (p s) (w s)) (m.angular (p s) (w s)) :=
    ⟨v,rfl,rfl⟩
  have d := (criterion (m:=m) (S:=Trace.hull m (p s,w s)) (fun _ x=>x.1) (Trace.closed l) (Trace.cart_prime l) i).mpr
    (fun a=>k (restrict c j a))
  obtain ⟨f,u,g⟩:=d
  rw [←(Trace.same_equations c j).1] at u
  refine ⟨f,u,fun t y e _ _ a b=>?_⟩
  exact RateWidth.mono (includes c j a b) (g _ (Trace.contains_arc c j (Trace.holds y)) e)

end
end Three.RateHull
