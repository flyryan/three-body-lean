import ExitSensorFinal

/-! The reciprocal size and the regular locus near the leading line. -/
namespace Three.ExitFive
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitSensor ExitBoundary
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {A B M N : Observe}


lemma at_line (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun t=>X m g v b q h t s) (𝓝[>] (0:ℝ)) (𝓝 (ExitLine.line s v q)) := by
  rw [← X_zero (m:=m) (b:=b) (g:=g) (h:=h)]
  exact ExitParameters.position c g b
    (tendsto_id.mono_right nhdsWithin_le_nhds) tendsto_const_nhds e

lemma stable (p : Scalene v) (c : TailChart.Branch m v q h)
    (r : ExitImpulse.regular v (ExitLine.line s v q)) (g : ℝ) (b : Point) (e : 1<s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ExitImpulse.regular v (t⁻¹ • X m g v b q h t s) := by
  filter_upwards [(at_line c g b e).eventually (ExitSmooth.stable p r), self_mem_nhdsWithin]
    with t a j
  have t0 : 0<t := j
  intro i
  rw [scale_lift]
  exact mul_pos (pow_pos (inv_pos.mpr t0) 2) (a i)

lemma project_limit {f : ℝ→Point} {x : Point} (u : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x))
    (L : Observe) :
    Tendsto (fun t => L (f t)) (𝓝[>] (0:ℝ)) (𝓝 (L x)) :=
  (L.toContinuousLinearMap.continuous.tendsto _).comp u

lemma at_one (c : TailChart.Branch m v q h) (u : Dual v q A B)
    (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun t=>A (X m g v b q h t s)) (𝓝[>] (0:ℝ)) (𝓝 1) :=
  (reference u s).1 ▸ project_limit (at_line c g b e) A

lemma live (c : TailChart.Branch m v q h) (u : Dual v q A B)
    (g : ℝ) (b : Point) (M N : Observe) (e : 1<s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), sample m g v b q h A B M N s t none ≠ 0 := by
  filter_upwards [(at_one c u g b e).eventually_ne one_ne_zero,self_mem_nhdsWithin] with t a j
  have t0 : 0<t := j
  change A (t⁻¹ • X m g v b q h t s) ≠ 0
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero t0.ne') a

theorem collapse (c : TailChart.Branch m v q h) (u : Dual v q A B)
    (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (ExitSensor.scale m g v b q h A s) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ExitSensor.scale m g v b q h A s t ≠ 0) := by
  have j:=at_one c u g b e
  have x : Tendsto (fun t : ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨?_,?_⟩
  · have y:=x.div j one_ne_zero
    rw [zero_div] at y
    exact y
  filter_upwards [j.eventually_ne one_ne_zero,self_mem_nhdsWithin] with t n a
  exact div_ne_zero (show 0<t from a).ne' n

end
end Three.ExitFive
