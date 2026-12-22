import ExitScaleneLocal

/-! Uncentered positions and arbitrary inertial drifts. -/
namespace Three.ExitScalene
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data ExitTransfer
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {S : Set Snapshot}


/-- The original three accelerations without any center restriction. -/
structure Newton (m : Data) (I : Set ℝ) (p u : ℝ→Triple) : Prop where
  op : IsOpen I
  interval : IsPreconnected I
  apart : ∀ t∈I,(p t).apart
  first : ∀ t∈I,TripleRate p (u t) t
  second : ∀ t∈I,TripleRate u (m.acceleration (p t)) t

lemma Newton.project (c : Newton m I p u) :
    m.Motion I (fun t=>((p t).pair,(u t).pair)) := by
  refine ⟨c.op,c.interval,fun t h=>(p t).admissible.mpr (c.apart t h),?_⟩
  intro t h
  have a := (c.first t h).pair.prodMk (c.second t h).pair
  rw [←m.actual_force (c.apart t h) (u t).pair] at a
  exact a

lemma Newton.center (c : Newton m I p u) :
    m.CartesianMotion I (fun t=>m.body (p t).pair) (fun t=>m.body (u t).pair) :=
  c.project.lift

theorem free (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (e : ∀ t∈I, MvPolynomial.eval (lengths (p t)) f=0) : f=0 := by
  exact relative_law c.project j h l fun t i=>by simpa only [equal] using e t i

theorem free_compact (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) {K : Set ℝ} (k : IsCompact K) (e : K⊆I) :
    {t ∈ K | MvPolynomial.eval (lengths (p t)) f=0}.Finite := by
  simpa only [equal,body_pair] using compact c.center j h (by simpa only [body_pair] using l) a k e

end
end Three.ExitScalene
