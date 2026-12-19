module

public import Horizon.Variations

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {m : Label → ℝ} {I : Set ℝ} {q v q' v' : ℝ → Row Label ℝ}
  {u b b' : Row Label ℝ} {n x y : V ℝ}

/-- Two motions with common asymptotic velocities but independent offsets. -/
structure Duo (m : Label → ℝ) (I : Set ℝ) (q v q' v' : ℝ → Row Label ℝ)
    (u b b' : Row Label ℝ) : Prop where
  first : Separate m I q v u
  second : Separate m I q' v' u
  base : Gives m q u b
  alt : Gives m q' u b'
  flat : ∀ᶠ t in atTop,Flat (q t)
  flat' : ∀ᶠ t in atTop,Flat (q' t)

lemma Separate.force_lead (s : Separate m I q v u) (i : Label) (j : Idx) :
    Head (fun t => force m (atScale q t) i j)
      (∑ l,predicted m u i l*(ribbon (u l) (force m u l) j-ribbon (u i) (force m u i) j)) := by
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  exact head_sum Finset.univ (f:=fun t l => grav m (atScale q t) i l*
    (atScale q t l j-atScale q t i j)) (fun l _ =>
      (s.predict i l).mul ((s.vector l j).sub (s.vector i j)))

lemma Separate.tide_lead (s : Separate m I q v u) (l : Gives m q u b)
    (a : row u n=0) (i : Label) :
    Head (tide m q n (u 0 ⬝ᵥ n) i)
      (∑ j,predicted m u i j*(pc (b j ⬝ᵥ n)-pc (b i ⬝ᵥ n))) :=
  head_sum _ (f:=fun t j => grav m (atScale q t) i j*
    (height q n (u 0 ⬝ᵥ n) j t-height q n (u 0 ⬝ᵥ n) i t))
    (p:=fun j=>predicted m u i j*(pc (b j ⬝ᵥ n)-pc (b i ⬝ᵥ n)))
    (fun j _ => (s.predict i j).mul ((s.normal_head l (row_eq.mp a) j).sub
      (s.normal_head l (row_eq.mp a) i)))

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma transfer (i : Label) (j : Idx) :
    Head (fun t => q t i j-q' t i j) (pc (b i j-b' i j)) ∧
    Head (fun t => t*(v t i j-v' t i j)) 0 := by
  apply (d.first.slope_at i j).paired (d.second.slope_at i j)
    (d.first.force_lead i j) (d.second.force_lead i j)
  refine ((d.base i j).sub (d.alt i j)).congr' ?_
  filter_upwards with t
  ring

lemma balance_z (a : row u n=0) (p : ∀ i,b' i ⬝ᵥ n=b i ⬝ᵥ n) (i : Label) :
    Head (fun t => t*(q t i ⬝ᵥ n-q' t i ⬝ᵥ n)) 0 ∧
    Head (fun t => t^2*(v t i ⬝ᵥ n-v' t i ⬝ᵥ n)) 0 := by
  have w := d.second.normal d.alt (row_eq.mp a) i
  have z := d.second.tide_lead d.alt a i
  simp only [p] at w z
  simpa only [height,vert,sub_sub_sub_cancel_right] using
    (d.first.normal d.base (row_eq.mp a) i).paired w (d.first.tide_lead d.base a i) z
end Duo

end Horizon
