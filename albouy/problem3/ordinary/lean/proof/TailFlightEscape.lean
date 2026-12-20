import TailFlightUnits

/-! The compact path indeed describes linear separation at the chosen end. -/
namespace Three.TailFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart Filter Topology Set
variable {m : Data} {a b : Point} {k T σ d ν : ℝ} {H : Track}

def spot (T : ℝ) := clip (clock T)

theorem at_spot (h : -3 < T) : spot T = index h := clip_eq (clock_mem h)

theorem spot_value (h : -3 < T) : (spot T:ℝ) = clock T := by rw [at_spot h,index_def]

theorem clock_limit : Tendsto clock atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 4 tendsto_id))

theorem spot_limit : Tendsto spot atTop (𝓝 0) := by
  have c : Tendsto clip (𝓝 0) (𝓝 (clip 0)) := continuous_clip.continuousAt
  have z : clip 0 = 0 := clip_coe (0:J)
  rw [z] at c
  exact c.comp clock_limit

theorem pos_spot (u : Sol m k a b H) (h : -3 < T) :
    pos m k a b H T = (T+4) • view (state a H) (spot T) := by
  rw [at_spot h, norm_pos u h, smul_smul, clock_eq h, one_smul]

theorem view_cont (f : Track) : Continuous (view f) :=
  continuous_pi (fun i => (f i).continuous)

theorem state_zero (a : Point) (H : Track) : view (state a H) 0 = a := by
  rw [TailChart.line,show ((0:J):ℝ)=0 from rfl,zero_smul,add_zero]

theorem ratio (u : Sol m k a b H) :
    Tendsto (fun t => (t+4)⁻¹ • pos m k a b H t) atTop (𝓝 a) := by
  have g := (view_cont (state a H)).continuousAt.tendsto.comp spot_limit
  rw [state_zero] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t h
  rw [pos_spot u h, inv_smul_smul₀ (by linarith : t+4≠0)]
  rfl

theorem separation (u : Sol m k a b H) (e : Edge) :
    Tendsto (fun t => dist (pos m k a b H t) e) atTop atTop := by
  have p := PathForce.rad_pos u.safe e 0
  have g := (radius (state a H) e).continuous.continuousAt.tendsto.comp spot_limit
  have y := Tendsto.atTop_mul_pos p
    (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_id) g
  apply y.congr'
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t h
  rw [pos_spot u h, dist_smul, abs_of_pos (by linarith : 0<t+4),←radius_value]
  rfl

theorem speed (m : Data) (k : ℝ) (a : Point) (H : Track) :
    Tendsto (vel m k a H) atTop (𝓝 a) := by
  let f := R m a H
  have c : Tendsto (M f) (𝓝 0) (𝓝 0) := by
    have z : M f 0 = 0 := funext fun i => moment_zero (f i)
    rw [←z]
    exact (M_rate f 0).continuousAt
  have v : Tendsto (fun t => (k * clock t ^ 2) • A m a) atTop (𝓝 0) := by
    have w := (tendsto_const_nhds (x:=k) |>.mul (clock_limit.pow 2)).smul
      (tendsto_const_nhds (x:=A m a))
    simpa using w
  have l := ((tendsto_const_nhds (x:=a)).sub v).sub
    ((tendsto_const_nhds (x:=2*k)).smul (c.comp clock_limit))
  simp only [sub_zero,smul_zero] at l
  exact l

end
end Three.TailFlight
