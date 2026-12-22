import MixedSampleCommon

/-! One witness with a limit determines a single polynomial relation on the late ray. -/
namespace Three.MixedSample
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow MixedRead MixedGraph
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v}


def realizes (J : Ideal Phase) (n : V ℝ) (m : Data) (g d : ℝ)
    (v q b : Point) (B : MixedRead.Test v) (T : Point →ₗ[ℝ] Point) (Y : ℝ → ℝ) :=
  ∀ᶠ s in atTop, ∃ Q Z P R : ℝ → Point,
    (∀ᶠ t in towards, both J n d v q b T (U m v g) s t (Q t) (Z t) (P t) (R t)) ∧
    Tendsto (fun t => B.linear (Z t-R t)/t) towards (𝓝 (Y s))

theorem equation {Y : ℝ → ℝ} (p : Apart v) (j : primary J n m g d v q B)
    (k : auxiliary T m g v q B) (l : realizes J n m g d v q b B T Y) :
    ∃ f : Polynomial (Polynomial ℝ), f ≠ 0 ∧
      ∀ᶠ s in atTop, SampleSwap.read (SampleLimit.atClock s) (Y s) f = 0 := by
  apply MixedGraph.equation (J:=J) (n:=n) (d:=d) (v:=v) (q:=q) (b:=b)
    (T:=T) (L:=B.linear) (OpenImpulse.measurable m v g)
  filter_upwards [l,common p j k b,OpenPortal.charts p m q] with s w c t
  obtain ⟨a⟩ := t
  obtain ⟨Q,Z,P,R,u,h₀⟩ := w
  have e := tendsto_nhds_unique h₀ (c a Q Z P R u)
  rw [e]
  exact ⟨u.mono fun _ r => ⟨_,_,_,_,r⟩,c a⟩

end
end Three.MixedSample
