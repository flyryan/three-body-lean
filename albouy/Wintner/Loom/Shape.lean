module

public import Loom.Test

@[expose] public section
noncomputable section
namespace Loom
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
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

abbrev site (m : ι→ℝ) (u : Row ι ℝ) (x : V ℝ) := level m (angle u x)

def stone (u : Row ι ℝ) := fun i j => (len (u j-u i))⁻¹^3
def stripe (m : ι→ℝ) (u : Row ι ℝ) (h : Profile) :=
  fun i j => if tag m u i j=h then stone u i j else 0

omit [Fintype ι] in
lemma stone_even (u : Row ι ℝ) : even (stone u) := by
  intro i j
  simp only [stone,len_sub (u i) (u j)]

lemma stripe_even (m : ι→ℝ) (u : Row ι ℝ) (h : Profile) : even (stripe m u h) := by
  intro i j
  rw [stripe,stripe,tag_flip m u i j,stone_even u i j]

lemma total (m : ι→ℝ) (u : Row ι ℝ) (x : V ℝ) :
    flow m (stone u) (site m u x)=angle (force m u) x := by
  unfold site
  rw [flow_level]
  exact Sail.image m u x

lemma piece (m : ι→ℝ) (u : Row ι ℝ) (h : Profile) (X : ι→ℝ) :
    flow m (stripe m u h) X=rows m u h X := by
  funext i
  simp only [flow,stripe,stone,rows,actOn,oneBin,sliceSum,interaction,mul_ite,
    ite_mul,mul_zero,zero_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h₀ : tag m u i j=h <;> simp only [h₀, ite_true,ite_false]

lemma center_fit (m : ι→ℝ) (e : L.Holds X) : L.Holds (level m X) := by
  apply e.both e (p:=1) (r:=0)
  intro i j
  simp only [diff,one_mul,zero_mul,add_zero]

lemma orthogonal (v : even P) (h : ∀ i,flow m P X i = a*X i)
    (f : ∀ i,flow m P Y i=k*Y i) (w : a≠k) : link m X Y=0 := by
  have e := symmetry v m X Y
  refine (mul_eq_zero.mp (show (a-k)*link m X Y=0 from ?_)).resolve_left (sub_ne_zero.mpr w)
  rw [sub_mul,link_comm m X Y]
  rw [←show link m X (flow m P Y)=k*link m Y X by
    simp only [link,f,mul_sum];apply Finset.sum_congr rfl;intros;ring]
  rw [e,show link m Y (flow m P X)=a*link m Y X by
    simp only [link,h,mul_sum];apply Finset.sum_congr rfl;intros;ring]
  ring

end Loom
