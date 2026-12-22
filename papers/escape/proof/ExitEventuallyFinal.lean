import ExitEventuallyArc

/-! Only finitely many visits after a given date to any proper squared-side equation. -/
namespace Three.ExitEventually
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitMotion ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase} {p u : ℝ → Triple}


open ExitScalene ExitTransfer MvPolynomial

theorem squares (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) (i : s∈I) :
    {t : ℝ | s≤t ∧ eval (lengths (p t)) f=0}.Finite := by
  apply (finite c j h.apart l (misses c j h l a) i).subset
  rintro t ⟨w,b⟩
  exact ⟨w,(at_date c (after c j i w) f).trans b⟩

theorem future (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) (i : s∈I) :
    {t : ℝ | s≤t ∧ eval (lengths (p t)) f=0}.Finite := by
  simpa only [equal,body_pair] using squares c.center j h
    (by simpa only [body_pair] using l) a i

end
end Three.ExitEventually
