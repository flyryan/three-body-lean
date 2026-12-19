module

public import Foam.Channel
public import Foam.Still
public import Shadow.Duo

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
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

private lemma aligned {x a : V ℝ} (h : x≠0) (l : (profile x a).2 = (profile x a).1^2)
    (k : Idx) : -a k=(profile x a).1 * x k := by
  have t := (dot_pos h).ne'
  have e : a+(profile x a).1 • x=0 := by
    apply dot_eq_zero
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm x a,profile]
    simp only [profile] at l
    field_simp at l ⊢
    linear_combination l
  have p := congrFun e k
  simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at p
  linarith

def dye (m : ι → ℝ) (u : Row ι ℝ) (g : Profile) : Row ι ℝ :=
  fun i k => rows m u g (fun j => u j k) i

lemma signal (B : Badge g) (s : Separate m I q v u) (i : ι) (k : Idx) :
    First (denom g)
      (∑ l,predicted m u i l*(ribbon (u l) (force m u l) k-ribbon (u i) (force m u i) k))
      (dye m u g i k) := by
  unfold dye rows actOn sliceSum
  refine First.sum _ fun j _ => ?_
  let a := u j k - u i k
  let d := -(force m u j k - force m u i k)
  have h : (tag m u i j).2=(tag m u i j).1^2 → d=(tag m u i j).1*a := by
    intro e
    by_cases h : j=i
    · simp [a,d,h]
    exact aligned (s.away j i h |> sub_ne_zero.mpr) e k
  have z : First (denom g) (line a d * invr (tag m u i j)^3)
      (if tag m u i j=g then a else 0) :=
    B.lift_integral (Sail.expect s i j).1 _ _ h
  convert z.scale (grav m u i j) using 1
  · simp only [predicted,ribbon,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,constV,
      line,a,d,tag,chart,pairs,map_neg,map_sub]
    ring
  · simp only [oneBin,interaction,grav,a]
    by_cases e : tag m u i j=g <;> simp [e]

lemma calm (s : Separate m I q v u) (i : ι) (b : Row ι ℝ) (n : V ℝ) :
    Twice (∑ j,predicted m u i j*(pc (b j ⬝ᵥ n)-pc (b i ⬝ᵥ n))) := by
  refine Twice.sum _ fun j _ => ?_
  have k : Twice (invr (chart m u i j)^3) := second_lift (Sail.expect s i j).1
  unfold predicted
  rw [show pc (grav m u i j)*invr (chart m u i j)^3*(pc (b j ⬝ᵥ n)-pc (b i ⬝ᵥ n))
      =pc (grav m u i j)*(pc (b j ⬝ᵥ n-b i ⬝ᵥ n)*invr (chart m u i j)^3) by rw [map_sub]; ring]
  exact (k.scale _).scale _

end Foam
