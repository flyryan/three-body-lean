import ScaleRayMotion
import OpenFlightFinal

/-! From a weak-coupling family of physical shifts to all but countably many length or speed scales. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set


variable {m : Data} {z : State} {n : ℕ} {c : Fin n → ℝ}

def Small (m : Data) (z : State) : Prop :=
  ∀ᶠ k in 𝓝 (0:ℝ), ∀ a b : ℝ, TailFlight.Scales m k a b →
    Patch.family (EndShift.reachable m (LaunchChart.launch m a b z))

theorem body_scale (m : Data) (a : ℝ) (q : Point) :
    m.body (a • q) = times3 a (m.body q) := by
  have h := m.centered_body (center (m.body_centered q) a)
  rw [pair_scale,m.body_pair] at h
  exact h

theorem launched (m : Data) (z : State) (R : Path) (x : ℝ) :
    LaunchChart.launch m (R.d x) (R.v x) z = R.launch (m.restore z) x := by
  simp only [LaunchChart.launch,TailFlight.bodies,TailPair.stretch,body_scale,
    Path.launch,restore]

theorem placement (m : Data) (h : LaunchChart.Clear z) : m.Valid (m.restore z) := by
  refine ⟨?_,m.body_centered _,m.body_centered _⟩
  change (m.body z.1).apart
  rw [←Triple.admissible,m.body_pair]
  simpa using h.2 0

theorem moving (m : Data) (h : LaunchChart.Clear z) : (m.restore z).2.pair ≠ 0 := by
  intro e
  change (m.body z.2).pair=0 at e
  rw [m.body_pair] at e
  have w := h.1 .x
  rw [e,RealPhase.dist,show edgeAt (0:Point) .x = 0 by funext i; rw [at_x]; rfl,
    zero_dot,Real.sqrt_zero] at w
  exact w rfl

theorem large (R : Path) (h : LaunchChart.Clear z) (d : Small m z)
    (a : ∀ i, 0 < c i) (o : StrictMono c) :
    ∀ᶠ x in atTop, R.Exact m (m.restore z) c x := by
  have l : Tendsto (fun x => m.G*(R.d x*(R.v x)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using R.weak.const_mul m.G
  filter_upwards [l.eventually d,eventually_gt_atTop (0:ℝ)] with x u b
  have j := R.hd x b
  have y := R.hv x b
  apply Path.of_family (placement m h) b _ a o
  rw [←launched]
  exact u _ _ ⟨j,y,by field_simp⟩

/-- Only the large-scale rank premise is needed. The conclusion is about
all real scales apart from a countable set, for the prescribed clocks. -/
theorem all_scales (R : Path) (h : LaunchChart.Clear z) (d : Small m z)
    (a : ∀ i, 0 < c i) (o : StrictMono c) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ x : ℝ, 0 < x → x ∉ bad →
      ∀ f : Sampled.Poly n, R.Observes m (m.restore z) c x f :=
  Path.all_arcs (placement m h) (moving m h) (large R h d a o)

theorem fixed_degree (R : Path) (h : LaunchChart.Clear z) (d : Small m z)
    (a : ∀ i, 0 < c i) (o : StrictMono c) (k : ℕ) :
    {x : ℝ | 0 < x ∧ ∃ f : Sampled.Poly n, f.totalDegree ≤ k ∧
      ¬R.Observes m (m.restore z) c x f}.Finite :=
  Path.finite_arcs (placement m h) (moving m h) (large R h d a o) k

end
end Three.ScaleRay
