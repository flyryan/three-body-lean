module

public import Ridge.Four

@[expose] public section
noncomputable section
namespace Ridge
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

/-- In the velocity diagram the normal offset is aligned with the
second axis, but its gravitational response has no transverse term. -/
structure Oriented (m : ι → ℝ) (u b : Row ι ℝ) (x y z : V ℝ) (k : ℝ) : Prop where
  plane : ∀ i j,(u i-u j) ⬝ᵥ z=0
  axes : coordinates x y z
  tilt : aligned u b y z
  rate : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k
  out : ∃ σ : Label → ι,tri (cut σ (angle u x)) (cut σ (angle u y))
    (cut σ (angle (force m u) x))≠0

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma equation (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι) :
    4*watch σ (angle u x) (angle u y) (predicted m u) (angle u y)+
      watch σ (angle u x) (angle u y) (inferred m u) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (inferred m u) (angle u y)=0 := by
  have c (i) : u i ⬝ᵥ z = u (σ 0) ⬝ᵥ z :=
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.plane _ _))
  obtain ⟨P,Q,U,H⟩ := tilted_zero s l e c x y σ
  have r₂ := ribbon_pair p.rate σ 0 1
  simp only [one_smul,zero_smul,zero_add,map_one,map_zero,mul_zero,sub_zero] at r₂
  simp only [slice,shared p.tilt σ,shared_sheet p.tilt,r₂,varied p.rate,cut_sum,cut_scale,
    map_zero,mul_zero,sub_zero,zero_smul,zero_add] at H
  rw [add_comm _ (cut σ (sheet (predicted m u) (col (angle u y)))),
    weighted_restrict,ribbon,tri_sub₁,tri_mul₁] at H
  unfold watch
  linear_combination H
end Oriented

end Ridge
