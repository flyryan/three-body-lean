import ExitIncrementFinal

/-! Extract the third coefficient of the velocity remainder. -/
namespace Three.ExitThird
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitDifferential
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


def K (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  ExitDifferential.second (fun t=>ExitFamily.gap m g v b q h t s)

def quotient (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  t⁻¹ • (divided m g v b q h t s-ExitResponse.C m g v b q h s)

def integrand3 (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  t⁻¹ • (integrand m g v b q h t s-integrand m g v b q h 0 s)

def rhs (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  fderiv ℝ (ExitSmooth.field m v g) (ExitIncrement.pair m g v b q h 0 s)
    (ExitIncrement.variation m g v b q h s)

theorem value (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, Tendsto (fun t=>quotient m g v b (offset m v δ) h t s)
      (𝓝[>] (0:ℝ)) (𝓝 (K m g v b (offset m v δ) h s)) := by
  filter_upwards [ExitFamily.base p d c g b,eventually_gt_atTop (1:ℝ)] with s a e
  exact ExitDifferential.extract (analytic_gap p e c (regular_line p m d s) g b) a.1

end
end Three.ExitThird
