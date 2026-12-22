import ExitDefectRows

/-! Seven phase readings force equality with the full physical shell. -/
namespace Three.ExitDefect
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ}


theorem complete (c : m.CartesianMotion I p u₁) (i : s∈I)
    (z : (p s,u₁ s)∈m.shell E ℓ) (l : ℓ≠0)
    (a : ∃ x : Seven → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x) :
    Trace.hull m (p s,u₁ s)=m.shell E ℓ := by
  obtain ⟨x,w⟩:=a
  have t : (cartEquations (Trace.arc I p u₁)).height ≤ 5 := by
    rw [cartesian_count (Trace.valid c)]
    have e : (equationsOf (Trace.arc I p u₁)).IsPrime := by
      rw [Trace.exact_ideal c i]
      exact Trace.prime _ _
    simpa using ExitDimension.total 5 e w (by decide)
  rw [(Trace.same_equations c i).1] at t
  rcases Trace.hull_nonzero z l with h|h
  · exact h.1
  exact False.elim ((by norm_num : ¬(6:ℕ∞)≤5) (h.trans t))

lemma high (c : m.CartesianMotion I p u₁) (i : s∈I)
    (k : S ⊆ m.shell E ℓ) (l : ℓ≠0) (a : m.Persists S)
    (e : m.algebraicOnEnergy E S) (r : (p s,u₁ s)∈S) (f : finiteRates S) :
    ¬∃ x : Seven → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u₁)) x := by
  intro w
  have u := Trace.smallest k e a r
  rw [complete c i (k r) l w] at u
  exact RealFibre.no_finite u f

end
end Three.ExitDefect
