module

public import Shoal.Arrival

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
/-- Integrating one horizontal force coefficient twice, with no free
    constant. The factor n(n+1) is inverted only in strictly positive
    degrees. We use 0⁻¹=0 to suppress degree zero. -/
def answer (f : ps) : ps := PowerSeries.mk fun n=> atₚ n f / (n*(n+1) : ℝ)

lemma answer_add (f w : ps) : answer (f+w)=answer f+answer w := by
  ext n
  simp only [answer,map_add,PowerSeries.coeff_mk,add_div]
lemma answer_sub (f w : ps) : answer (f-w)=answer f-answer w := by
  ext n
  simp only [answer,map_sub,PowerSeries.coeff_mk,sub_div]
lemma answer_mul (a : ℝ) (f : ps) : answer (pc a*f)=pc a*answer f := by
  ext n
  simp only [answer,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,mul_div_assoc]

def Reply (R : Graph) (c : ℝ) (f : ps) (A : ℂ) := Scaled R c 0 (answer f) A

namespace Reply
variable (d : Route α (denom h) R)
include d

lemma add (i : Reply R c f A) (j : Reply R c w B) : Reply R c (f+w) (A+B) := by
  rw [Reply,answer_add]
  exact Scaled.add d i j
lemma sub (i : Reply R c f A) (j : Reply R c w B) : Reply R c (f-w) (A-B) := by
  rw [Reply,answer_sub]
  exact Scaled.sub d i j
lemma mul (i : Reply R c f A) (a : ℝ) : Reply R c (pc a*f) (a*A) := by
  rw [Reply,answer_mul]
  exact (Scaled.lit d a).mul d i
lemma unique (i : Reply R c f A) (j : Reply R c w B) (e : f=w) : A=B := by
  subst w
  exact Scaled.unique d i j
end Reply

end Shoal
