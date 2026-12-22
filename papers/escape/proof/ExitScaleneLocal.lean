import ExitScalenePosition

/-! Polynomial zeros are isolated throughout the entire ordinary arc. -/
namespace Three.ExitScalene
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data ExitTransfer
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {S : Set Snapshot}


open MvPolynomial

theorem at_date (c : m.CartesianMotion I p u) (i : t∈I) (f : MvPolynomial Edge ℝ) :
    Window.along p u (readSides f) t = eval (lengths (p t)) f := by
  rw [equal]
  exact reading c.project i f

lemma misses (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) : readSides f ∉ equationsOf (Trace.arc I p u) := by
  intro b
  apply a
  apply ordinary c j h l
  intro t i
  rw [←at_date c i]
  exact Trace.on_arc.mp b t i

theorem isolated (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) (i : s∈I) :
    ∀ᶠ t in 𝓝 s,t≠s → eval (lengths (p t)) f≠0 := by
  filter_upwards [Window.isolated c (misses c j h l a) i,
    eventually_mem_set.mpr (c.op.mem_nhds i)] with t b k
  rwa [←at_date c k]

theorem compact (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) {K : Set ℝ} (k : IsCompact K) (e : K⊆I) :
    {t ∈ K | eval (lengths (p t)) f=0}.Finite := by
  apply (Window.finite c (misses c j h l a) k e).subset
  rintro t ⟨w,b⟩
  exact ⟨w,(at_date c (e w) f).trans b⟩

end
end Three.ExitScalene
