module

public import Oar.Close

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}

namespace Mode

variable (p : Mode m u b L x y z k a c)
include p


lemma accel : Comb (angle u x) (angle u y) (angle (force m u) x) a c :=
  fun i j=>(p.pitch.second i j).trans (add_comm _ _)

lemma crosses (s : Separate m I q v u) (l : Gives m q u b)
    (f : resolves m u L x) (g : resolves m u L y) (o : aligned u b y z) (i : ι) :
    Head (fun t=>t*L.err (angle (q t) z) i) 0 := by
  have a : L.Holds (angle b z) :=
    p.pitch.hX.both p.pitch.hX (p:=1) (r:=0) (fun i j=>by rw [o i j,one_mul,zero_mul,add_zero])
  have h := err_head L (f:=fun t=>t^3 • angle (force m (q t)) z)
    (normal_force s l (p.pitch.uniform' L.o)) i
  rw [p.pitch.vanish_err g f a] at h
  simp only [err_scale] at h
  have n := stop s l p.pitch.fit (p.pitch.closed g f p.pitch.fit) i z
  have z₀ := n.start
  rw [a i] at z₀
  refine (h.raise_zero (r:=2) (by decide) n.vel n.stop).raise_one ?_ z₀
  filter_upwards [n.pos,eventually_gt_atTop 0] with t d j
  have w (u : ℝ) : t^2*u/t/t=u := by field_simp
  rw [w]
  exact d

lemma intercept (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (o : aligned u b y z)
    (f : resolves m u L x) (g : resolves m u L y) (i : ι) :
    L.err (angle b y) i=0 := by
  have X := p.pitch.side_bound s l g f i x p.pitch.hY (p.pitch.hY.both p.pitch.hX p.accel)
  have Y := p.pitch.side_bound s l g f i y p.pitch.hX (p.pitch.hY.both p.pitch.hX p.rate)
  have Z := p.crosses s l f g o i
  have A w := first_column s w
  have B := measure (f:=fun t=>angle (atScale q t) y)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A y) (s.normal_head l (p.pitch.uniform' L.o))
  have C := measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A x) (s.normal_head l (p.pitch.uniform' L.o))
  have D := measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t=>angle (atScale q t) y) L (A x) (A y)
  have H := (((X.mul B).sub (Y.mul C)).add (Z.mul D)).zero (by
    filter_upwards [e,eventually_gt_atTop 0] with t k ht
    exact identity k L x y z i ht _)
  rw [zero_mul,add_zero,floor o p.accel,side o p.rate] at H
  simp only [map_zero,mul_zero,zero_mul,zero_sub,neg_eq_zero] at H
  have a := congrArg PowerSeries.constantCoeff H
  simpa [sub_eq_zero, p.base, mul_eq_zero] using a


end Mode

end Oar
