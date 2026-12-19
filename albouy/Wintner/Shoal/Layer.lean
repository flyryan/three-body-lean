module

public import Shoal.Respond

@[expose] public section
noncomputable section
namespace Shoal
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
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
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
lemma integrated {F₁ F₂ F₃ : bk} {a b r : ℝ}
    (d : Tide.Balance 0 F₁ F₂ F₃) (w : atₑ 0 F₁=pc r-px*pc a)
    (v : atₑ 0 F₂=pc r) (e : atₚ 0 (atₑ 1 F₁)=b) :
    answer (atₑ 0 F₃)=atₑ 1 F₁-pc b := by
  have o := d.first 0
  have s := d.second 0
  simp only [w,v,Nat.add_zero,Nat.cast_zero,Nat.cast_one,
    zero_mul,zero_add,one_mul,map_sub,PowerSeries.derivative_C,Derivation.leibniz,
    PowerSeries.derivative_X,smul_eq_mul,mul_zero,zero_add,mul_one] at o s
  ext n
  rw [answer,PowerSeries.coeff_mk,map_sub,PowerSeries.coeff_C]
  by_cases z : n=0
  · simp [z,e]
  have i := congrArg (atₚ n) o
  have j := congrArg (atₚ n) s
  simp only [map_sub,map_zero,map_add,tick_coeff,PowerSeries.coeff_C,ite_eq_right z] at i j
  rw [ite_eq_right z,sub_zero]
  have e' : (n:ℝ)≠0 := by exact_mod_cast z
  rw [div_eq_iff (by positivity)]
  linear_combination j - (n+1)*i

def feed (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (k : Idx) : ps :=
  ∑ j,predicted m u i j*(ribbon (u j) (Four.force m u j) k-ribbon (u i) (Four.force m u i) k)

lemma input (d : Route α (denom h) R) (s : Separate m I q v u) (l : Chart q v Q W K)
    (o : Gives m q u b) (j : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k)))
    (i : ι) (k : Idx) :
    Reply R c (feed m u i k) (J i k-↑(b i k)) := by
  have n := integrated (l.balance s i k) (l.initialQ s i k) (l.initialW s i k) (datum l o i k)
  have w := (l.force m i k).start (Shadow.force_lead s i k)
  have a := j i k 0
  simp only [drop_coeff,zero_add,Nat.cast_zero,mul_zero,PowerSeries.coeff_C,ite_true] at a
  rw [Reply,feed,←w,n]
  exact a.sub d (Scaled.lit d _)

end Shoal
