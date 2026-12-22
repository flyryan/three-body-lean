import ExitFiveLeading

/-! Limits of the four coordinates after removing the leading size. -/
namespace Three.ExitFive
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitSensor ExitBoundary
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {A B M N : Observe}


lemma factor (p : Scalene v) (c : TailChart.Branch m v q h)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun t=>product v (X m g v b q h t s)/product v q)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have w (i : Edge) := (ExitSmooth.lift_an p r.apart i).continuousAt.tendsto.comp
    (at_line c g b e)
  have j : Tendsto (fun t=>product v (X m g v b q h t s))
      (𝓝[>] (0:ℝ)) (𝓝 (product v (ExitLine.line s v q))) :=
    ((w .x).mul (w .y)).mul (w .z)
  have n:=(product_pos r).ne'
  rw [product_line p] at j n
  simpa only [div_self n] using (j.div_const (product v q))

lemma tail_one {f k : ℝ→ℝ} {a : ℝ→Point} {x : Point}
    (u : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1))
    (w : Tendsto k (𝓝[>] (0:ℝ)) (𝓝 1))
    (d : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 x)) (L : Observe) :
    Tendsto (fun t=> (f t)⁻¹^4 * (k t * L (a t))) (𝓝[>] (0:ℝ)) (𝓝 (L x)) := by
  simpa only [inv_one, one_pow, one_mul] using
    ((u.inv₀ one_ne_zero).pow 4).mul (w.mul (project_limit d L))

def readings (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (M N : Observe) :=
  ExitView.triple (ExitColumn.height v q) M N
    (ExitFlight.change m g v b (TailChart.drive m 0 v q)) (ExitResponse.C m g v b q h)

set_option maxHeartbeats 740000 in
theorem coordinates (p : Scalene v) (c : TailChart.Branch m v q h) (u : Dual v q A B)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (M N : Observe) (e : 1<s)
    (d : Tendsto (fun t=>divided m g v b q h t s) (𝓝[>] (0:ℝ))
      (𝓝 (ExitResponse.C m g v b q h s))) :
    ∀ i, Tendsto (fun t=>ExitSensor.lower m g v b q h A B M N s t i) (𝓝[>] (0:ℝ))
      (𝓝 (Three.Radial.cons s (readings m g v b q h M N s) i)) := by
  have a:=at_one c u g b e
  have k:=factor p c r g b e
  rintro (_|j)
  · have b₁:=project_limit (at_line c g b e) B
    rw [(reference u s).2.1] at b₁
    have b₂:=(a.inv₀ one_ne_zero).mul b₁
    rw [inv_one, one_mul] at b₂
    exact b₂
  fin_cases j
  · exact project_limit (ExitFlight.limit c g b e) (ExitColumn.height v q)
  · exact tail_one a k d M
  · exact tail_one a k d N

end
end Three.ExitFive
