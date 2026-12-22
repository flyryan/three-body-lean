import ExitFiveNormalized

/-! Five independent observations in the family at every nonzero displacement. -/
namespace Three.ExitFive
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitSensor ExitBoundary
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {A B M N : Observe}


lemma approaches_line (p : Scalene v) (d : δ ≠ 0)
    (c : TailChart.Branch m v (offset m v δ) h) (u : Dual v (offset m v δ) A B)
    (g : ℝ) (b : Point) (M N : Observe) :
    approaches (ExitSensor.scale m g v b (offset m v δ) h A)
      (ExitSensor.lower m g v b (offset m v δ) h A B M N)
      (fun s => Three.Radial.cons s (readings m g v b (offset m v δ) h M N s)) := by
  filter_upwards [ExitResponse.limit p d c g b, eventually_gt_atTop (1:ℝ)] with s y r
  exact ⟨(collapse c u g b r).1, (collapse c u g b r).2,
    coordinates p c u (regular_line p m d s) M N r y⟩

theorem transfer (p : Scalene v) (d : δ ≠ 0)
    (c : TailChart.Branch m v (offset m v δ) h) (u : Dual v (offset m v δ) A B)
    (f : ExitAlong.free (readings m g v b (offset m v δ) h M N)) :
    full (sample m g v b (offset m v δ) h A B M N) := by
  apply ExitWeights.descend weights
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
    exact live c u g b M N e
  intro k r
  apply ExitBoundary.raise (approaches_line p d c u g b M N) (ExitBoundary.clock f) k
  filter_upwards [r] with s y
  filter_upwards [y,self_mem_nhdsWithin] with t a n
  rw [transform _ _ _ _ _ _ _ _ _ _ _ (show 0<t from n)] at a
  exact a

theorem free (p : Scalene v) (d : δ ≠ 0) (c : TailChart.Branch m v (offset m v δ) h)
    (n : g≠0) (b : Point) :
    ∃ A B M N : Observe, Dual v (offset m v δ) A B ∧
      full (sample m g v b (offset m v δ) h A B M N) := by
  obtain ⟨A,B,u⟩ := exists_dual p m d
  obtain ⟨M,N,k⟩ := ExitResponse.free p d c n b
  exact ⟨A,B,M,N,u,transfer p d c u k⟩

end
end Three.ExitFive
