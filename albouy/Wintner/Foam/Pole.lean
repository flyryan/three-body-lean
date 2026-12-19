module

public import Foam.Tally

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ}

lemma both {d f e : ℝ} {z : ℂ} (r₀ : z.im≠0)
    (q : aeval z (Horizon.curve g)=0)
    (p : aeval z (atom d (a*d) f (a*f) e g)=0) :
    d=0 ∧ f=0 := by
  rw [atom,map_add,map_mul,map_mul,q,zero_mul,zero_mul,add_zero] at p
  rw [upper,map_sub,map_mul,q,zero_mul,zero_sub,neg_eq_zero,map_mul,map_mul] at p
  have e := (mul_eq_zero.mp p).resolve_left (mul_ne_zero (by simp) (tangent_ne r₀ g))
  simp only [map_sub,map_mul,aeval_X,aeval_C,algR] at e
  have h : (1-z*a)*(d-z*f)=0 := by linear_combination e
  rcases mul_eq_zero.mp h with t|t
  · have u := vanish_linear (x:=1) (y:=-a) r₀ (by push_cast;linear_combination t)
    norm_num at u
  have u := vanish_linear (x:=d) (y:=-f) r₀ (by push_cast;linear_combination t)
  exact ⟨u.1,neg_eq_zero.mp u.2⟩

lemma parallel_size {A : ι→ι→ℝ}
    (p : Comb (angle u x) (angle u y) (angle (force m u) x) a 0) :
    size σ m u A (angle (force m u) x) (angle u y) g =
      a * size σ m u A (angle u x) (angle u y) g := by
  rw [size,p.read,zero_smul,add_zero,tri_mul₂,size]

lemma cross_size {h : Profile} (d : Visit m I q v u b g)
    (p : Comb (angle u x) (angle u y) (angle (force m u) x) a 0)
    (c : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k)
    (e : ∀ i j, (u i-u j) ⬝ᵥ z=0) (t : aligned u b y z)
    (σ : Label→ι) (j : h∈bins m u) (w : mixed h) :
    size σ m u (pivot u (dye m u g)) (angle u x) (angle u y) h=0 ∧
      size σ m u (pivot (force m u) (dye m u g)) (angle u x) (angle u y) h=0 := by
  obtain ⟨r,t₁,t₂⟩ := complex_root w
  have hv := d.single c e t σ j t₁ t₂
  rw [tally,parallel_size p,parallel_size p] at hv
  exact both t₁ t₂ hv

end Foam
