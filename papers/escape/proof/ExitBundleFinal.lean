import ExitBundleCoordinates

/-! Transfer algebraic independence from the limiting readings to the physical chart. -/
namespace Three.ExitBundle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitSensor ExitBoundary ExitFive
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {ι : Type} {A B L : Observe} {M N : ι → Observe} {d : ℝ}


lemma approaches_line (p : Scalene v) (d : δ ≠ 0)
    (c : TailChart.Branch m v (offset m v δ) h) (u : Dual v (offset m v δ) A B)
    (g : ℝ) (b : Point) (M N : ι → Observe) :
    approaches (ExitSensor.scale m g v b (offset m v δ) h A)
      (ExitPaired.lower m g v b (offset m v δ) h A B M N)
      (fun s => Three.Radial.cons s (readings m g v b (offset m v δ) h M N s)) := by
  filter_upwards [ExitResponse.limit p d c g b,ExitThird.value p d c g b,
    eventually_gt_atTop (1:ℝ)] with s y l r
  exact ⟨(collapse c u g b r).1, (collapse c u g b r).2,
    coordinates p c u (regular_line p m d s) M N r y l⟩

theorem transfer [Fintype ι] (p : Scalene v) (d : δ ≠ 0)
    (c : TailChart.Branch m v (offset m v δ) h) (u : Dual v (offset m v δ) A B)
    (f : ExitAlong.free (readings m g v b (offset m v δ) h M N)) :
    full (ExitPaired.sample m g v b (offset m v δ) h A B M N) := by
  apply ExitWeights.descend ExitPaired.wt
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
    exact ExitFive.live c u g b A B e
  intro k r
  apply ExitBoundary.raise (approaches_line p d c u g b M N) (ExitBoundary.clock f) k
  filter_upwards [r,ExitProjected.zero p d c g b] with s y w
  filter_upwards [y,self_mem_nhdsWithin] with t a n
  rw [ExitPaired.transform w A B M N (show 0<t from n)] at a
  exact a

end
end Three.ExitBundle
