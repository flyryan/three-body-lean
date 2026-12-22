import ExitPairedFinal

/-! Recover the height reading and an arbitrary family of mixed velocity readings. -/
namespace Three.ExitBundle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitSensor ExitBoundary ExitFive
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {ι : Type} {A B L : Observe} {M N : ι → Observe} {d : ℝ}


def bundle (v q : Point) (M N : ι → Observe) (G C K : ℝ → Point) (s : ℝ) :=
  Three.Radial.cons (ExitColumn.height v q (G s))
    (fun i=>M i (C s) + ExitPaired.normal v (N i) (K s))

def readings (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track)
    (M N : ι → Observe) :=
  bundle v q M N (ExitFlight.change m g v b (TailChart.drive m 0 v q))
    (ExitResponse.C m g v b q h) (ExitThird.K m g v b q h)

set_option maxHeartbeats 650000 in
theorem coordinates (p : Scalene v) (c : TailChart.Branch m v q h) (u : Dual v q A B)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (M N : ι → Observe) (e : 1<s)
    (j : Tendsto (fun t=>divided m g v b q h t s) (𝓝[>] (0:ℝ)) (𝓝 (ExitResponse.C m g v b q h s)))
    (l : Tendsto (fun t=>ExitThird.quotient m g v b q h t s) (𝓝[>] (0:ℝ))
      (𝓝 (ExitThird.K m g v b q h s))) :
    ∀ i, Tendsto (fun t=>ExitPaired.lower m g v b q h A B M N s t i) (𝓝[>] (0:ℝ))
      (𝓝 (Three.Radial.cons s (readings m g v b q h M N s) i)) := by
  have a:=at_one c u g b e
  have k:=ExitFive.factor p c r g b e
  rintro (_|(_|i))
  · exact ExitFive.coordinates p c u r A B e j none
  · exact project_limit (ExitFlight.limit c g b e) (ExitColumn.height v q)
  have f := (tail_one a k j (M i)).add (a.mul (tail_one a k l (ExitPaired.normal v (N i))))
  rw [one_mul] at f
  exact f

end
end Three.ExitBundle
