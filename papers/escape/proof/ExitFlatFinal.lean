import ExitFlatFamily

/-! Finite velocity choices on an algebraic family force genuinely spatial motion at every date. -/
namespace Three.ExitFlat
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates 
variable {m : Data} {p u : ℝ → Triple} {I : Set ℝ} {v : Point} {s : ℝ}
  {n ℓ : V ℝ} {h : ℝ} {S : Set Snapshot}


theorem spatial (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : S ⊆ m.shell h ℓ) (prime : (cartEquations S).IsPrime)
    (b : m.Persists S) (e : m.algebraicOnEnergy h S)
    (r : (p s,u s)∈S) (f : finiteRates S) :
    ℓ≠0 ∧ ∀ t∈I, ∀ n : V ℝ, n≠0 → ¬inPlane n (p t,u t) := by
  have out : ∀ t∈I, ∀ n : V ℝ, n≠0 → ¬inPlane n (p t,u t) := by
    intro t d n y z
    exact (result c d j a l k prime b e (b c i d r) y z).2.2.2.1 f
  refine ⟨?_,out⟩
  rintro rfl
  obtain ⟨n,d,w⟩ := Trace.state_plane (k r)
  exact out s i n d w

theorem zero (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (z : m.angular (p s) (u s) = 0) :
    ∃ n : V ℝ, n≠0 ∧
      Trace.hull m (p s,u s) = slice m (m.energy (p s) (u s)) 0 n ∧
      (cartEquations (Trace.arc I p u)).height=6 := by
  have y : (p s,u s)∈m.shell (m.energy (p s) (u s)) 0 :=
    ⟨Trace.valid c _ (Trace.holds i),rfl,z⟩
  obtain ⟨n,d,w⟩:=Trace.state_plane y
  have k : (p s,u s)∈slice m (m.energy (p s) (u s)) 0 n := ⟨y,w⟩
  exact ⟨n,d,complete c i j a l k d,(equations c i j a l k d).2.2⟩

end
end Three.ExitFlat
