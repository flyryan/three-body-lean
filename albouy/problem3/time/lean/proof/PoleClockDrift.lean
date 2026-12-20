import PoleClockCycle

/-! Eliminate a constant drift by going round one cycle, without division at later zeros. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


open Set
variable {K : E → E} {F G H : E → ℝ} {v : ℝ}

def slope (K : E → E) (F : E → ℝ) (x : E) := fderiv ℝ F x (K x)

theorem Cycle.near (c : Cycle O K x) : Tendsto c.point (𝓝 0) (𝓝 x) := by
  simpa only [c.start] using (c.run 0).continuousAt.tendsto

theorem Cycle.affine (c : Cycle O K x)
    (a : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ H (c.point t))
    (b : ∀ᶠ t in 𝓝 (0:ℝ), slope K H (c.point t) = v) :
    ∀ᶠ t in 𝓝 (0:ℝ), H (c.point t) = H x - c.date 0 * v + c.date t * v := by
  let F := fun t => H (c.point t) - c.date t*v
  have d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F 0 t := by
    filter_upwards [a,b] with t i j
    have r := i.hasFDerivAt.comp_hasDerivAt t (c.run t)
    rw [map_smul,smul_eq_mul,show fderiv ℝ H (c.point t) (K (c.point t)) = _ from j] at r
    have p := ((c.time t (mem_univ _)).differentiableAt.hasDerivAt).mul_const v
    have m := r.sub p
    rw [sub_self] at m
    exact m
  obtain ⟨l,r,u,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  have b (t) (k : t ∈ Ioo l r) : HasDerivAt F 0 t := e k
  filter_upwards [isOpen_Ioo.mem_nhds u] with t h
  have g := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ F (Ioo l r) from fun y i => (b y i).differentiableAt.differentiableWithinAt)
    (fun y i => (b y i).deriv) h u
  simpa only [F,c.start] using sub_eq_iff_eq_add.mp g

theorem Cycle.still (c : Cycle O K x) (a : AnalyticAt ℝ H x)
    (b : ∀ᶠ y in 𝓝 x, slope K H y = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), H (c.point t) = H x := by
  have e := c.affine ((c.near.eventually a.eventually_analyticAt).mono
    fun _ i => i.differentiableAt) (c.near.eventually b)
  simpa only [mul_zero,sub_zero,add_zero] using e

/-- Even a local nonzero drift is impossible if its numerator and
denominator come back to their starting values analytically. -/
theorem Cycle.no_drift (c : Cycle O K x) (a : AnalyticOnNhd ℝ F O)
    (b : AnalyticOnNhd ℝ G O) (p : G x ≠ 0)
    (d : ∀ᶠ t in 𝓝 (0:ℝ), slope K (fun y => F y / G y) (c.point t) = v) : v = 0 := by
  have k : AnalyticAt ℝ (fun y => F y / G y) x :=
    (a _ (c.start ▸ c.inside 0)).div (b _ (c.start ▸ c.inside 0)) p
  exact c.constant a b p (c.affine ((c.near.eventually k.eventually_analyticAt).mono
    fun _ i => i.differentiableAt) d)

end
end Three.PoleClock
