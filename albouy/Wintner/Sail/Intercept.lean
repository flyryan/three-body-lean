module

public import Sail.Surface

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

lemma ratio {A C r s p : ℝ} (hp : p≠0) (k : C≠0)
    (z : pc r * (-px*pc C*pc p) - pc s*((1-px*pc A)*pc p)=0) :
    r=0 ∧ s=0 := by
  have h : pc s-px*(pc A*pc s-pc C*pc r)=0 := by
    apply mul_right_cancel₀ ((map_ne_zero_iff pc PowerSeries.C_injective).mpr hp)
    rw [zero_mul]
    linear_combination -z
  obtain ⟨u,v⟩ := strip h
  rw [u,map_zero,mul_zero,zero_sub,neg_eq_zero] at v
  exact ⟨PowerSeries.C_injective (((mul_eq_zero.mp v).resolve_left
    ((map_ne_zero_iff pc PowerSeries.C_injective).mpr k)).trans (map_zero _).symm),u⟩

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma intercept (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (o : aligned u b y z)
    (f : resolves m u L x) (g : resolves m u L y) (i : ι) :
    L.err (angle b x) i=0 ∧ L.err (angle b y) i=0 := by
  have X := p.side_bound s l f g i x p.hX (p.hX.both p.hY p.first)
  have Y := p.side_bound s l f g i y p.hY (p.hX.both p.hY p.second)
  have Z := p.cross_bound s l f g o i
  have A w := first_column s w
  have B := measure (f:=fun t=>angle (atScale q t) y)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A y) (s.normal_head l (p.uniform' L.o))
  have C := measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A x) (s.normal_head l (p.uniform' L.o))
  have D := measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t=>angle (atScale q t) y) L (A x) (A y)
  have H := (((X.mul B).sub (Y.mul C)).add (Z.mul D)).zero (by
    filter_upwards [e,eventually_gt_atTop 0] with t k ht
    exact identity k L x y z i ht _)
  rw [zero_mul,add_zero,floor o p.first,side o p.second] at H
  exact ratio p.base p.tilt H

theorem affine (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (o : aligned u b y z) :
    ∀ᶠ t in atTop,L.res (q t)=0 := by
  obtain ⟨f,g⟩ := p.governs s l e o
  have h : L.res b=0 := by
    funext i
    obtain ⟨X,Y⟩ := p.intercept s l e o f g i
    have Z : L.Holds (angle b z) :=
      p.hY.both p.hY (p:=1) (r:=0) (fun i j=>by rw [o i j,one_mul,zero_mul,add_zero])
    have r := p.axes (L.res b i) (by rw [L.drop,Z i])
    rwa [L.drop,L.drop,X,Y,zero_smul,zero_smul,zero_add] at r
  apply lock s p.fit (fun _ h=>p.closed f g h)
  have d := (L.res.continuous.tendsto _).comp l.tend
  simp only [Function.comp_def,corrected,map_add,map_sub,map_smul,h,p.fit,
    p.closed f g p.fit,smul_zero,sub_zero,add_zero] at d
  exact d

end Pitch

end Sail
