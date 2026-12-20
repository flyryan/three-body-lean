import PlaneRatioFibre

/-! No additional rational first integral on any compatible plane at any energy. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


open PlanePath

theorem constant (a : compatible n ℓ) (v : g ∉ equationsOf (slice m h ℓ n))
    (z : LevelRatio.bracket m g f ∈ equationsOf (slice m h ℓ n)) :
    ∃ t : ℝ, f - sc t * g ∈ equationsOf (slice m h ℓ n) := by
  by_contra! b
  obtain ⟨A⟩ := Frame.axes n
  obtain ⟨w,k,j⟩ := PlanePath.one a A v
  obtain ⟨ε,e,u⟩ := Metric.mem_nhds_iff.mp ((near k).and
    ((PlanePath.continuous k g).eventually_ne j) :
    {x | ready m h ℓ A x ∧ value m h ℓ A g x ≠ 0} ∈ 𝓝 w)
  let U := Metric.ball w ε
  let F := ratio m h ℓ A g f
  have c : ∀ x ∈ U, ContinuousAt F x := fun x i =>
    (PlanePath.continuous (u i).1 f).div (PlanePath.continuous (u i).1 g) (u i).2
  have t := small_fibers (U:=U) a z b (A:=A) (fun _ i => u i)
  apply b (F w)
  apply detects a (Metric.ball_mem_nhds w e) (A:=A) (fun _ i => (u i).1)
  intro x i
  exact numerator a (u i).1 (u i).2
    (flat_value Metric.isOpen_ball (convex_ball w ε) c t i (Metric.mem_ball_self e))

theorem zero (a : compatible n ℓ) (z : LevelRatio.bracket m g f ∈ equationsOf (slice m h ℓ n))
    (k : r ∈ slice m h ℓ n) (u : observe (relative r) g ≠ 0)
    (y : observe (relative r) f = 0) : f ∈ equationsOf (slice m h ℓ n) := by
  have v : g ∉ equationsOf (slice m h ℓ n) := fun t => u (t _ ⟨r,k,rfl⟩)
  obtain ⟨c,b⟩ := constant a v z
  have d := b _ ⟨r,k,rfl⟩
  rw [map_sub,map_mul,read_scalar k.1.1,y,zero_sub,neg_eq_zero] at d
  have e := (mul_eq_zero.mp d).resolve_right u
  rwa [e,map_zero,zero_mul,sub_zero] at b

end
end Three.PlaneRatio
