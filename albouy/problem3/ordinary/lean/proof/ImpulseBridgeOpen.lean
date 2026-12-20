import ImpulseBridgeNewton

/-! The Newtonian sufficient conditions persist under small changes of position and velocity. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

lemma moving (p : State) :
    ContinuousAt (fun q : State => edgeAt q.2 .x ×₃ edgeAt q.2 .y) p := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [cross,at_x,at_y] <;> fun_prop

lemma local_distinct (b : Good c A p) (e f : Edge) :
    ∀ᶠ q in 𝓝 p, e ≠ f → shift A e q ≠ shift A f q ∨ height A e q ≠ height A f q := by
  by_cases k : e=f
  · exact Eventually.of_forall fun _ j => (j k).elim
  have r (i) := ImpulseGeometry.smooth b.smooth (b.nonzero i) (b.hi i) c
  rcases b.apart e f k with t|t
  · have y := ((r e).2.1.continuousAt.ne_iff_eventually_ne
      (r f).2.1.continuousAt).mp t
    exact y.mono fun _ z _ => .inl z
  · have y := ((r e).2.2.continuousAt.ne_iff_eventually_ne
      (r f).2.2.continuousAt).mp t
    exact y.mono fun _ z _ => .inr z

theorem eligible_near {m : Data} (b : Eligible m p) :
    ∀ᶠ q in 𝓝 p, Eligible m q := by
  let _ : Fintype Edge := ⟨{.x,.y,.z},by intro e; cases e <;> simp⟩
  have w : Good (factors m) (PathForce.A m) p := b
  have u := (moving p).eventually_ne w.velocity
  have v : ∀ᶠ q in 𝓝 p, ∀ e, 0 < height (PathForce.A m) e q :=
    eventually_all.mpr fun e =>
      (ImpulseGeometry.smooth w.smooth (w.nonzero e) (w.hi e) (factors m)).2.2.continuousAt.eventually
        (lt_mem_nhds (w.hi e))
  have d := eventually_all.mpr fun e => eventually_all.mpr fun f => local_distinct w e f
  exact ((u.and v).and d).mono fun _ h =>
    ⟨h.1.1,h.1.2,w.wi,h.2,force m h.1.1⟩

theorem open_eligible (m : Data) : IsOpen {p | Eligible m p} :=
  isOpen_iff_mem_nhds.mpr fun _ h => eligible_near h

end
end Three.ImpulseBridge
