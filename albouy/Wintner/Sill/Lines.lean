module

public import Sill.Tones
public import Ridge.Four
public import Crown.Matches

@[expose] public section
noncomputable section
namespace Sill
open Set Filter Topology Polynomial

open Four hiding gap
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
open Tide hiding link
open Reef Foam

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
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {s : ℝ}
def slide (X Z : ι→ℝ) (c : ℝ) := fun i=>Z i+c*X i
def line (m : ι→ℝ) (u : Row ι ℝ) (X Z : ι→ℝ) (g : Profile) (r : ℝ) : Face ι :=
  fun i j=>tag m u i j=g ∧ slope X Z i j=r

lemma line_flip : Ridge.symmetric (line m u X Z g r) := by
  intro i j
  unfold line
  rw [Ridge.tag_flip m u i j,slope_flip X Z i j]

lemma line_eq : flow m (band m u X Z g r) Y=actOn m u (line m u X Z g r) Y := by
  funext i
  simp only [flow,band,cell,stone,actOn,line,sliceSum,interaction,mul_ite,
    ite_mul,mul_zero,zero_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h₀ : tag m u i j=g ∧ slope X Z i j=r <;> simp only [h₀,ite_false,mul_one]

omit [Fintype ι] in
lemma line_slope (l : X i≠X j) : slope X Z i j=r-c ↔
    slide X Z c i-slide X Z c j=r*(X i-X j) := by
  rw [slope,div_eq_iff (sub_ne_zero.mpr l.symm)]
  unfold slide
  constructor <;> intro e <;> linear_combination -e

variable (d : Deck m u b L x y z k a)
include d

lemma hit_line (sp : 0<s) :
    Ridge.Hit (slide AX Z c) AY AX r s i j ↔
      line m u AX Z (angleTag a k s) (r-c) i j := by
  have t : mixed (angleTag a k s) := (angle_mixed d.distinct).2 sp.ne'
  constructor
  · intro f
    have y' : UY j≠UY i := by
      rw [←sub_ne_zero,←Ridge.diff m UY]
      exact sub_ne_zero.mpr f.height.symm
    refine ⟨?_,(line_slope f.side).2 f.line⟩
    rw [which d y',←Ridge.diff m UX,←Ridge.diff m UY,abs_sub_comm,abs_sub_comm (AY j),
      f.rate,mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr f.height)).ne']
  · rintro ⟨eq,t'⟩
    obtain ⟨n,v⟩ := (oblique_iff d (i:=i) (j:=j)).mp (eq.symm ▸ t)
    have hx : AX i ≠ AX j := by
      rw [ne_comm,←sub_ne_zero,Ridge.diff]
      exact sub_ne_zero.mpr n
    have hy : AY i ≠ AY j := by
      rw [ne_comm,←sub_ne_zero,Ridge.diff]
      exact sub_ne_zero.mpr v
    refine ⟨hy,hx,(line_slope hx).mp t',?_⟩
    have g := (moves d sp.le (show i≠j from fun e=>hx (congrArg AX e)) eq).2
    rw [←Ridge.diff m UX,←Ridge.diff m UY,abs_sub_comm,abs_sub_comm (AY j)] at g
    exact (div_eq_iff (abs_pos.mpr (sub_ne_zero.mpr hy)).ne').mp g

end Sill
