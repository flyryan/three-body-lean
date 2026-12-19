module

public import Loom.Action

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

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma expand_pivot (W : Row ι ℝ) (i j : ι) :
    pivot u W i j=(angle u x j-angle u x i)*(angle W x j-angle W x i)+
      (angle u y j-angle u y i)*(angle W y j-angle W y i) := by
  simp only [Shadow.pivot,Sail.pairs]
  rw [split_dot p.axes (g:=W j-W i) (p.flat j i)]
  simp only [sub_dotProduct,angle]

lemma measure (W : Row ι ℝ) (g : Profile) (i : ι) :
    basket m u (pivot u W) g (angle u y) i=
      flow m (N m u x y g) (angle W x) i+portionY a k g*rows m u g (angle W y) i := by
  simp only [flow,N,basket,bias,Sail.pairs,rows,actOn,sliceSum,oneBin,interaction,mul_sum,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases t : tag m u i j=g
  · subst g
    simp only [ite_true,expand_pivot p W]
    by_cases r : len (u j-u i)=0
    · simp [r]
    field_simp
    linear_combination m j*(angle W y j-angle W y i)*(sizeY p i j)
  simp [t]

lemma mixed_axial (t : Quiet m u y) (w : g∈bins m u) (r : mixed g) :
    axial (site m u y) (rows m u g (angle u y)) :=
  Linear.scalar (t _ w r) (sym _ _ _) p.mass

lemma fit_y (t : Quiet m u y) : resolves m u L y := by
  intro h w r
  obtain ⟨v,f⟩ := t h w r
  apply p.hY.both p.hY (p:=v) (r:=0)
  intro i j
  rw [f,zero_mul,add_zero]

end Loom
