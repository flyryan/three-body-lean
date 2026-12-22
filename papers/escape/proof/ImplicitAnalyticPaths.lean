import ImplicitAnalyticSquare
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-! Uniform positivity and analytic roots of continuous real functions on a compact space. -/
namespace Three.ImplicitAnalytic
noncomputable section
open Filter Topology
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def sq (a : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun t => Real.sqrt (a t), a.continuous.sqrt⟩

lemma pos_open {a : C(X,ℝ)} (p : ∀ t, 0<a t) :
    ∀ᶠ b in 𝓝 a, ∀ t, 0<b t := by
  by_cases n : Nonempty X
  · obtain ⟨x,_,e⟩ := isCompact_univ.exists_isMinOn ⟨Classical.choice n, Set.mem_univ _⟩
      a.continuous.continuousOn
    filter_upwards [Metric.ball_mem_nhds a (p x)] with b j
    rw [Metric.mem_ball,dist_eq_norm] at j
    intro y
    have u := (b-a).norm_coe_le_norm y
    rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at u
    have k : a x ≤ a y := e (Set.mem_univ y)
    linarith [(abs_lt.mp (lt_of_le_of_lt u j)).1]
  exact Eventually.of_forall fun _ t => False.elim (n ⟨t⟩)

theorem sqrt {p : C(X,ℝ)} (e : ∀ t, 0<p t) : AnalyticAt ℝ sq p := by
  have w : sq p*sq p = p := by
    ext t
    exact Real.mul_self_sqrt (e t).le
  have g : ∀ t, 0<sq p t := fun t => Real.sqrt_pos.mpr (e t)
  have r : IsUnit (sq p+sq p) := ContinuousMap.isUnit_iff_forall_ne_zero _ |>.mpr
    (fun t => (add_pos (g t) (g t)).ne')
  obtain ⟨f,h,k,d⟩ := root r.mul_val_inv
  rw [w] at h k d
  apply h.congr
  have j := pos_open g
  rw [←k] at j
  filter_upwards [d,h.continuousAt.eventually j] with u z l
  ext t
  change f u t = Real.sqrt (u t)
  exact ((Real.sqrt_mul_self (l t).le).symm).trans
    (congrArg Real.sqrt (congrArg (fun y : C(X,ℝ) => y t) z))

end
end Three.ImplicitAnalytic
