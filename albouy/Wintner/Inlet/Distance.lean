module

public import Inlet.Branch

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
lemma Chart.initialDistance (s : Separate m I q v u) (l : Chart q v Q W K)
    (t : j≠i) : atₑ 0 (distance Q i j) =
      pc ((u j-u i) ⬝ᵥ (u j-u i))*poly (chart m u i j) := by
  have v := (l.square i j).start ((pair_signal s i j).dot (pair_signal s i j))
  rw [ribbon_dot (show Sail.pairs u i j≠0 from sub_ne_zero.mpr (s.away j i t))] at v
  exact v

variable {n₁ : ℕ}
def other (Q : Row ι bk) (i j : ι) := ∑ l : Idx,fluct (Q j l-Q i l)

omit [Fintype ι] in
lemma divide (Q : Row ι bk) (i j : ι) : distance Q i j=bc (atₑ 0 (distance Q i j))+
    bx*other Q i j := by
  have e : distance Q i j=∑ l : Idx,(Q j l-Q i l)^2 := by
    simp only [distance,dotProduct,Pi.sub_apply,pow_two]
  rw [e,map_sum,map_sum,other,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [PowerSeries.coeff_zero_eq_constantCoeff,map_pow,←PowerSeries.coeff_zero_eq_constantCoeff]
  exact Tide.square _

/-- All positive coefficients contain a factor from a displaced layer. -/
def Near (R : Graph) (c : ℝ) (N : ℕ) (Q W : Row ι bk) :=
  ∀ l : ℕ, l≤N → ∀ i k, Level R c (Q i k) (W i k) l

namespace Near
omit [Fintype ι]
lemma pos (u : Near R c n₁ Q W) (i : ι) (k : Idx) : Through R c n₁ 0 (Q i k) :=
  Level.through (W:=W i k) fun l e=>u l e i k
lemma tail (u : Near R c (n₁+1) Q W) (i : ι) (k : Idx) :
    Through R c n₁ 0 (drop (Q i k)) := by
  intro j m
  rw [drop_coeff]
  exact (u (j+1) (by omega) i k).pos.weaken (by omega)

variable (d : Route α (denom h) R)
include d

lemma ordinary (u : Near R c n₁ Q W) (i j : ι) :
    Through R c n₁ 0 (distance Q i j) := by
  unfold distance dotProduct
  apply Through.sum d
  intro k _
  have f := (u.pos j k).sub d (u.pos i k)
  exact (f.mul d f).weaken (by decide)

lemma remainder (u : Near R c (n₁+1) Q W) (i j : ι) :
    Through R c n₁ 0 (other Q i j) := by
  unfold other
  apply Through.sum d
  intro k _
  have l : Through R c n₁ 0 (Q j k-Q i k) :=
    ((u.pos j k).sub d (u.pos i k)).shorten (Nat.le_succ _)
  have w := (u.tail j k).sub d (u.tail i k)
  have eq : drop (Q j k)-drop (Q i k)=drop (Q j k-Q i k) := by
    apply PowerSeries.ext
    intro n
    rw [map_sub,drop_coeff,drop_coeff,drop_coeff,map_sub]
  rw [eq] at w
  have j' := Through.constant (n:=n₁) d (l 0 (Nat.zero_le _))
  simp only [Nat.cast_zero,mul_zero,add_zero] at j'
  exact ((l.add d j').mul d w).weaken (by decide)
end Near

end Inlet
