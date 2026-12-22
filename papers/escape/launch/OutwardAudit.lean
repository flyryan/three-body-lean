import OutwardDates
import OutwardOpen
import Lean.Util.CollectAxioms

open Three Three.RealPhase Three.RealPhase.Data Three.Outward Set Filter Topology

-- Raw finite hypotheses: no orbit, asymptotic triangle or freedom property.
example (m : Data) (q v : Point) (d a : ℝ) (hd : 0 < d) (ha : 0 < a)
    (cost : 3*m.G*(m.m₁+m.m₂+m.m₃) < a*d^2)
    (outward : ∀ e, ∃ i, d < edgeAt q e i ∧ d+2*a < edgeAt v e i)
    (spatial : (edgeAt q .x ×₃ edgeAt q .y) ⋆₃ edgeAt v .y ≠ 0)
    (unequal : ∀ e, ImpulseSieve.speed q (Axial.left e) ≠ ImpulseSieve.speed q (Axial.right e))
    (x : a < edgeAt v .x 0) (y : a < edgeAt v .y 1)
    (minor : (|edgeAt v .x 1|+a) * (|edgeAt v .y 0|+a) <
      (edgeAt v .x 0-a) * (edgeAt v .y 1-a))
    (speeds : (|edgeAt v .x 0|+a)^2 + (|edgeAt v .x 1|+a)^2 + (|edgeAt v .x 2|+a)^2 <
      (edgeAt v .y 1-a)^2) :
    ∃ I p w b, m.CartesianMotion I p w ∧ Ici 0 ⊆ I ∧
      p 0 = m.body q ∧ w 0 = m.body v ∧ CycleTips.ordinary b ∧ ‖b-v‖ ≤ a ∧
      Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 b) ∧
      cartEquations (Trace.arc I p w) =
        cartEquations (m.shell (m.energy (p 0) (w 0)) (m.angular (p 0) (w 0))) := by
  have h : Test m q v d a :=
    ⟨⟨hd,ha,cost,outward⟩,⟨x,y,minor,speeds⟩,spatial,unequal⟩
  obtain ⟨I,p,w,b,c,r,i,j,e,k,l,_⟩ := h.flight
  refine ⟨I,p,w,b,c,r,i,j,e,k,l,?_⟩
  rw [i,j]
  exact (h.determining c (r self_mem_Ici) i j).2

-- No hidden launch hypothesis. The same orbit precedes every rate list.
example :
    let m : Data := ⟨1,2,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
    let S := m.shell (148343/60) ![180,90,0]
    ∃ I p w, m.CartesianMotion I p w ∧ Ici 0 ⊆ I ∧
      p 0 = ⟨![-1,-2,0], ![2,-2,0], ![-1,2,0]⟩ ∧
      w 0 = ⟨![-10,-20,-15], ![20,-20,-15], ![-10,20,15]⟩ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ e, (5/2)*(1+t) < RealPhase.dist (p t).pair e) ∧
      equationsOf (Trace.arc I p w) = equationsOf S ∧
      ∀ n (r : Fin (n+1) → ℝ), FastOrigin.Windows I p w S r ↔ Function.Injective r :=
  Outward.Example.realized

-- A polynomial on even a short arc transfers to each comparison state.
example {I : Set ℝ} {p w : ℝ → Triple} (c : Outward.Example.m.CartesianMotion I p w)
    (i : 0 ∈ I) (x : p 0 = Outward.Example.P) (y : w 0 = Outward.Example.V₀)
    (f : CartesianRing) (law : ∀ t ∈ I, MvPolynomial.eval (cartVars (p t,w t)) f = 0)
    (r : Snapshot) (hr : r ∈ Outward.Example.m.shell (148343/60) ![180,90,0]) :
    MvPolynomial.eval (cartVars r) f = 0 := by
  have e := (Outward.Example.passes.determining c i (x.trans Outward.Example.positions.symm)
    (y.trans Outward.Example.velocities.symm)).2
  rw [Outward.Example.shell_eq] at e
  have g : f ∈ cartEquations (Trace.arc I p w) := by
    rintro _ ⟨t,k,rfl⟩
    exact law t k
  rw [e] at g
  exact g r hr

#print axioms Three.Outward.Test.flight
#print axioms Three.Outward.Test.determining
#print axioms Three.Outward.Test.windows
#print axioms Three.Outward.Test.exceptions
#print axioms Three.Outward.Example.realized
#print axioms Three.Outward.isOpen_test

open Lean Elab Command in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in [`OutwardBounds, `OutwardRay, `OutwardLimit, `OutwardLevel, `OutwardOpen,
      `OutwardExample, `OutwardDates] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isAxiom then throwError "project axiom {ci.name}"
      for a in ← Lean.collectAxioms ci.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unapproved axiom {a} at {ci.name}"
