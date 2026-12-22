import ExitSpeedFinal

/-! Vanishing of every phase polynomial transfers through a common state. -/
namespace Three.ExitTransfer
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase}


lemma exchange (c : m.Motion I z) (i : s∈I) {J : Set ℝ} {y : ℝ→State}
    (w : m.Motion J y) (j : t∈J) (a : z s=y t)
    (l : ∀ u∈I, observe (z u) P=0) : ∀ u∈J, observe (y u) P=0 := by
  have r {K : Set ℝ} {f : ℝ→State} {x : ℝ} (p : m.Motion K f) (e : x∈K) :
      (∀ u∈K, observe (f u) P=0) ↔ ∀ n : ℕ, observe (f x) (m.derivative^[n] P)=0 := by
    have v := (Trace.on_arc (p:=fun u=>m.body (f u).1) (v:=fun u=>m.body (f u).2)
      (I:=K) (f:=P)).symm
    rw [Trace.exact_ideal p.lift e,Trace.at_time] at v
    simpa only [relative,body_pair,Prod.mk.eta] using v
  apply (r w j).mpr
  rw [←a]
  exact (r c i).mp l

end
end Three.ExitTransfer
