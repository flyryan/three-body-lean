import OpenEquationReference

/-! The target reading is an algebraic function of time under two geometric hypotheses. -/
namespace Three.OpenEquation
noncomputable section
open RealPhase Filter Topology SampleMode SampleWindow OpenImpulse OpenBox TailKernel TailChart TailFlight TailPair LaunchChart OpenPortal ImpulseSieve ExitPlane OpenSecant OpenReading
variable {v q x z : Point} {m : Data} {n : V ℝ} {s t g d : ℝ} {J : Ideal Phase}
  {Q Z : ℝ → Point} {p : State} {u : Bundle} {R : ℝ → Point} {h : Params → Track} {b : Point}


def scalar (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  difference v (OpenResponse.C m g v b q h s)

theorem common (p : Apart v) (c : TailChart.Branch m v q h)
    (u : samples J n m g d v b q h) (l : lock J n m g d v q) :
    ∀ᶠ s in atTop, criteria J n d v q (U m v g) (difference v) s (scalar m g v b q h s) := by
  filter_upwards [OpenPortal.charts p m q,OpenRay.late p q,
    witness p c u,OpenResponse.limit p c g b,l] with s z e w r k
  obtain ⟨a⟩ := z
  refine ⟨w.mono fun t y => ⟨_,_,y⟩,?_⟩
  have t := OpenReading.read p e a w (k a _ _ w)
  have j : scalar m g v b q h s = difference v (drift a g) :=
    tendsto_nhds_unique ((OpenReading.linear v).continuous_of_finiteDimensional.continuousAt.tendsto.comp r) t
  rw [j]
  intro Q Z y
  exact OpenReading.read p e a y (k a Q Z y)

theorem algebraic (p : Apart v) (c : TailChart.Branch m v q h)
    (u : samples J n m g d v b q h) (l : lock J n m g d v q) :
    ∃ f : Polynomial (Polynomial ℝ), f ≠ 0 ∧
      ∀ᶠ s in atTop, SampleSwap.read (SampleLimit.atClock s) (scalar m g v b q h s) f = 0 :=
  SampleWindow.equation (OpenImpulse.measurable m v g) (SampleWindow.linear v) (common p c u l)

theorem derivative (p : Apart v) (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt (scalar m g v b q h)
      (difference v (OpenRegular.field m v g
        (ExitLine.line s v q,U m v g (ExitLine.line s v q)))) s := by
  filter_upwards [OpenResponse.correction p c g b] with s r
  exact ExitAngle.read r (OpenReading.linear v)

end
end Three.OpenEquation
