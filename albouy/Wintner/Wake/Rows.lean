module

public import Wake.Dot

@[expose] public section
noncomputable section
namespace Wake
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


lemma action (m : ι→ℝ) (u : Row ι ℝ) (g : Profile) (x : V ℝ) :
    angle (Foam.dye m u g) x = rows m u g (angle u x) := by
  funext i
  simp only [angle,dotProduct,Foam.dye,Sail.rows,actOn,sliceSum,sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases t : oneBin m u g i j
  · simp only [t,ite_true,interaction,angle,dotProduct,←Finset.sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  simp [t]

omit [Fintype ι] in
lemma extract {U V T : ι→ℝ} {a b c : ℝ} (u : L.Holds U) (v : L.Holds V) (n : c≠0)
    (h : ∀ i, a*U i+b*V i=c*T i) : L.Holds T := by
  apply u.both v (p:=a/c) (r:=b/c)
  intro i j
  field_simp
  linear_combination h j-h i

namespace Deck
variable (p : Deck m u b L x y z k a)
include p

lemma effect (W : Row ι ℝ) (g : Profile) (i : ι) :
    a*basket m u (Shadow.pivot u W) g (angle u y) i+
      (-1)*basket m u (Shadow.pivot (force m u) W) g (angle u y) i =
      (g.1+a)*rows m u g (angle W y) i := by
  simp only [rows,actOn,sliceSum,oneBin,interaction,basket,bias,Sail.pairs,mul_sum,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : tag m u i j=g
  · subst g
    simp only [ite_true]
    by_cases r : len (u j-u i)=0
    · simp [r]
    field_simp
    linear_combination m j*(p.paired W i j)
  simp [e]
end Deck

end Wake
