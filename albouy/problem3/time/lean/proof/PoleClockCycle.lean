import PoleClockFactor

/-! Two local tests using analytic continuation. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


open Set

theorem Ready.visible (a : Ready O f) (o : IsOpen O) (b : x ∈ O)
    (p : ∃ᶠ z in 𝓝 ((0:ℝ),x), f z ≠ 0) : Visible O f := by
  obtain ⟨U,c,W,w,i⟩ := mem_nhds_prod_iff.mp ((a.analytic b).eventually_analyticAt)
  obtain ⟨l,r,h,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp c
  obtain ⟨⟨s,y⟩,j,m⟩ := (p.and_eventually (prod_mem_nhds
    (isOpen_Ioo.mem_nhds h) (inter_mem w (o.mem_nhds b)))).exists
  refine ⟨y,m.2.2,?_⟩
  intro d
  have v : AnalyticOnNhd ℝ (fun t => f (t,y)) (Ioo l r) := by
    intro t q
    have e : AnalyticAt ℝ f (t,y) := i ⟨k q,m.2.1⟩
    exact e.comp (f:=fun t => (t,y)) (x:=t) (analyticAt_id.prod analyticAt_const)
  exact j (v.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
    analyticOnNhd_const isPreconnected_Ioo h d m.1)

/-- A closed circuit of the limiting vector field, with an analytic
change of variable. Only the elapsed time needs to be nonzero. -/
structure Cycle (O : Set E) (K : E → E) (x : E) where
  point : ℝ → E
  date : ℝ → ℝ
  period : ℝ
  start : point 0 = x
  finish : point period = x
  gain : date period ≠ date 0
  inside : ∀ t, point t ∈ O
  path : AnalyticOnNhd ℝ point univ
  time : AnalyticOnNhd ℝ date univ
  run : ∀ t, HasDerivAt point (deriv date t • K (point t)) t

/-- An analytic quotient on a periodic path cannot agree locally
with a nonconstant affine function of physical time. -/
theorem Cycle.constant {K : E → E} (c : Cycle O K x) {F G : E → ℝ}
    (a : AnalyticOnNhd ℝ F O) (b : AnalyticOnNhd ℝ G O) (p : G x ≠ 0) {u v : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), F (c.point t) / G (c.point t) = u + c.date t * v) : v = 0 := by
  have l : AnalyticOnNhd ℝ (fun t => F (c.point t)) univ :=
    fun t z => (a _ (c.inside t)).comp (c.path t z)
  have r : AnalyticOnNhd ℝ (fun t => G (c.point t)) univ :=
    fun t z => (b _ (c.inside t)).comp (c.path t z)
  have e : (fun t => F (c.point t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => (u+c.date t*v)*G (c.point t)) := by
    have j : G (c.point 0) ≠ 0 := by rwa [c.start]
    filter_upwards [h,(r 0 (mem_univ _)).continuousAt.eventually_ne j] with t k q
    exact (div_eq_iff q).mp k
  have w := l.eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const.add (c.time.mul analyticOnNhd_const)).mul r)
      isPreconnected_univ (mem_univ _) e
  have j := w (mem_univ 0)
  have k := w (mem_univ c.period)
  simp only [c.start,c.finish,Pi.add_apply] at j k
  exact mul_left_cancel₀ (sub_ne_zero.mpr c.gain) (by
    rw [mul_zero,sub_mul]
    exact sub_eq_zero.mpr (add_left_cancel (mul_right_cancel₀ p (k.symm.trans j))))

end
end Three.PoleClock
