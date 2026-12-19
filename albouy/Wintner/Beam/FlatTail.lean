module

public import Beam.AtInfinity

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

lemma tiny {q v a : ℝ → ℝ} (s : Normal q v a 0)
    (h : Tendsto a atTop (𝓝 0)) : Tendsto (fun t=>t*q t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨B,w⟩ := eventually_atTop.mp
    (((s.pos.and s.vel).and (h.eventually (Metric.ball_mem_nhds _ (half_pos e)))).and
      (eventually_gt_atTop 0))
  have b := (w B le_rfl).2
  have l := two_steps b (half_pos e).le (fun t d => (w t d).1.1.1)
    (v:=v) (q:=q) (by
      intro t d
      refine ⟨_,(w t d).1.1.2,?_⟩
      have m := (w t d).1.2
      rw [Real.dist_eq,sub_zero] at m
      have p := (w t d).2
      rw [abs_div,abs_div,abs_of_pos p,abs_of_pos (sq_pos_of_pos p),
        show |a t|/t^2/t = |a t|/t^3 by ring]
      exact div_le_div_of_nonneg_right m.le (by positivity))
    s.start s.stop
  filter_upwards [eventually_ge_atTop B] with t d
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (w t d).2,mul_comm]
  exact lt_of_le_of_lt ((le_div_iff₀ (w t d).2).mp (l t d).2) (half_lt_self e)

omit [Fintype ι] in
lemma projected_normal {q v h : ι → ℝ → ℝ} {Y : ι → ℝ}
    (a : ∀ i,Normal (q i) (v i) (h i) (Y i)) (b : L.Holds Y) (i : ι) :
    Normal (fun t=>L.err (fun k=>q k t) i) (fun t=>L.err (fun k=>v k t) i)
      (fun t=>L.err (fun k=>h k t) i) 0 := by
  refine ⟨?_,?_,err_limit b (f:=fun t j=>q j t) (fun k=>(a k).start) i,
    err_limit (L:=L) (Y:=fun _=>0) (f:=fun t j=>v j t)
      (fun i=>by simp [Grid.err]) (fun k=>(a k).stop) i⟩
  · filter_upwards [(a i).pos,(a L.o).pos,(a L.a).pos,(a L.c).pos] with t p q r k
    exact (((p.fun_sub q).fun_sub ((r.fun_sub q).mul_const _)).fun_sub
      ((k.fun_sub q).mul_const _))
  filter_upwards [(a i).vel,(a L.o).vel,(a L.a).vel,(a L.c).vel] with t p q r k
  convert (((p.fun_sub q).fun_sub ((r.fun_sub q).mul_const (L.p i))).fun_sub
    ((k.fun_sub q).mul_const (L.r i))) using 1
  all_goals first | rfl | (unfold Grid.err; ring)

lemma short (n : Net m u L x) (s : Separate m I q v u) (l : Gives m q u b)
    {r : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (a : L.Holds (angle b y)) (i : ι) :
    Tendsto (fun t=>t*L.err (angle (q t) y) i) atTop (𝓝 0) := by
  obtain ⟨P,p,w⟩ := n.terminal s l e a
  have g := projected_normal (s.normal l e) a i
  have h := tiny g (err_limit p (f:=fun t k=>tide m q y r k t) w i)
  simpa only [Grid.err,angle,height,sub_sub_sub_cancel_right] using h

end Beam
