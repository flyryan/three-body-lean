module

public import Sail.Residual
public import Horizon.Higher

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

lemma err_d {t : ℝ} (L : Grid ι) (i : ι) (x : V ℝ) (d : HasDerivAt q W t) :
    HasDerivAt (fun r=>L.err (angle (q r) x) i) (L.err (angle W x) i) t := by
  simp only [←L.drop]
  exact Four.dot_deriv (hasDerivAt_pi.mp (L.res.hasFDerivAt.comp_hasDerivAt t d) i) x

lemma stop (s : Separate m I q v u) (l : Gives m q u b)
    (e : L.res u=0) (f : L.res (force m u)=0) (i : ι) (x : V ℝ) :
    Normal (fun t=>L.err (angle (q t) x) i) (fun t=>L.err (angle (v t) x) i)
      (fun t=>t^3*L.err (angle (force m (q t)) x) i) (L.err (angle b x) i) := by
  have g := (L.res.continuous.tendsto _).comp l.tend
  simp only [Function.comp_def,corrected,map_add,map_sub,map_smul,e,f,smul_zero,sub_zero,add_zero] at g
  have h := (L.res.continuous.tendsto _).comp s.speeds
  rw [e] at h
  refine ⟨s.late.mono (fun t d => err_d L i x (s.run.first t d)),?_,?_,?_⟩
  · filter_upwards [s.late,eventually_gt_atTop 0] with t d k
    have r (a : ℝ) : t^3*a/t^2/t=a := by field_simp
    rw [r]
    exact err_d L i x (s.run.second t d)
  · simp only [←L.drop]
    exact limit_dot (tendsto_pi_nhds.mp g i) x
  simp only [←L.drop]
  simpa only [Function.comp_apply,Pi.zero_apply,zero_dotProduct] using limit_dot (tendsto_pi_nhds.mp h i) x

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma side_bound (s : Separate m I q v u) (l : Gives m q u b)
    (f : resolves m u L x) (g : resolves m u L y) (i : ι)
    (w : V ℝ) (h : L.Holds (angle u w)) (k : L.Holds (angle (force m u) w)) :
    Head (fun t=>L.err (angle (q t) w) i) (pc (L.err (angle b w) i)) := by
  have j := err_head L (f:=fun t=>t^2 • angle (force m (q t)) w) (force_head s w) i
  rw [p.leading f g w h k] at j
  apply (stop s l p.fit (p.closed f g p.fit) i w).lead
  intro n
  refine (j.unshift n).congr ?_
  filter_upwards with t
  rw [err_scale]
  ring

lemma cross_bound (s : Separate m I q v u) (l : Gives m q u b)
    (f : resolves m u L x) (g : resolves m u L y) (o : aligned u b y z) (i : ι) :
    Head (fun t=>t*L.err (angle (q t) z) i) 0 := by
  have a : L.Holds (angle b z) :=
    p.hY.both p.hY (p:=1) (r:=0) (fun i j=>by rw [o i j,one_mul,zero_mul,add_zero])
  have h := err_head L (f:=fun t=>t^3 • angle (force m (q t)) z)
    (normal_force s l (p.uniform' L.o)) i
  rw [p.vanish_err f g a] at h
  simp only [err_scale] at h
  have n := stop s l p.fit (p.closed f g p.fit) i z
  have z₀ := n.start
  rw [a i] at z₀
  refine (h.raise_zero (r:=2) (by decide) n.vel n.stop).raise_one ?_ z₀
  filter_upwards [n.pos,eventually_gt_atTop 0] with t d j
  have w (u : ℝ) : t^2*u/t/t=u := by field_simp
  rw [w]
  exact d

end Pitch

end Sail
