module

public import Crown.Velocity

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four Tilt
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

/-- Two motions with common asymptotic velocities but independent offsets. -/
structure Duo (m : ι → ℝ) (I : Set ℝ) (q v q' v' : ℝ → Row ι ℝ)
    (u b b' : Row ι ℝ) : Prop where
  first : Separate m I q v u
  second : Separate m I q' v' u
  base : Gives m q u b
  alt : Gives m q' u b'
  flat : ∀ᶠ t in atTop,leanOn (q t)
  flat' : ∀ᶠ t in atTop,leanOn (q' t)

lemma force_lead (s : Separate m I q v u) (i : ι) (j : Idx) :
    Head (fun t => force m (atScale q t) i j)
      (∑ l,predicted m u i l*(ribbon (u l) (force m u l) j-ribbon (u i) (force m u i) j)) := by
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  exact head_sum Finset.univ (f:=fun t l => grav m (atScale q t) i l*
    (atScale q t l j-atScale q t i j)) (fun l _ =>
      (Sail.predict s i l).mul ((Sail.vector s l j).sub (Sail.vector s i j)))

lemma tide_lead (s : Separate m I q v u) (l : Gives m q u b)
    (a : ∀ i,u i ⬝ᵥ n=r) (i : ι) :
    Head (tide m q n r i)
      (∑ j,predicted m u i j*(pc (b j ⬝ᵥ n)-pc (b i ⬝ᵥ n))) :=
  head_sum _ (f:=fun t j => grav m (atScale q t) i j*
    (height q n r j t-height q n r i t))
    (p:=fun j=>predicted m u i j*(pc (b j ⬝ᵥ n)-pc (b i ⬝ᵥ n)))
    (fun j _ => (Sail.predict s i j).mul ((s.normal_head l a j).sub
      (s.normal_head l a i)))

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma transfer (i : ι) (j : Idx) :
    Head (fun t => q t i j-q' t i j) (pc (b i j-b' i j)) ∧
    Head (fun t => t*(v t i j-v' t i j)) 0 := by
  apply (d.first.slope_at i j).paired (d.second.slope_at i j)
    (force_lead d.first i j) (force_lead d.second i j)
  refine ((d.base i j).sub (d.alt i j)).congr' ?_
  filter_upwards with t
  ring

lemma balance_z (a : ∀ i,u i ⬝ᵥ n=r) (p : ∀ i,b' i ⬝ᵥ n=b i ⬝ᵥ n) (i : ι) :
    Head (fun t => t*(q t i ⬝ᵥ n-q' t i ⬝ᵥ n)) 0 ∧
    Head (fun t => t^2*(v t i ⬝ᵥ n-v' t i ⬝ᵥ n)) 0 := by
  have w := d.second.normal d.alt a i
  have z := tide_lead d.second d.alt a i
  simp only [p] at w z
  simpa only [height,vert,sub_sub_sub_cancel_right] using
    (d.first.normal d.base a i).paired w (tide_lead d.first d.base a i) z
end Duo

end Shadow
