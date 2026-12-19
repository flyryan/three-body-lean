module

public import Shoal.Layer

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
def tint (J : Row ι ℂ) (x : V ℝ) (i : ι) : ℂ := J i ⬝ᵥ Inlet.cast x

omit [Fintype ι] in
lemma tint_col (J : Row ι ℂ) (x : V ℝ) (i : ι) :
    tint (J-embed b) x i = tint J x i - ↑(angle b x i) := by
  simp only [tint,angle,Matrix.vec3_dotProduct,Inlet.cast,Inlet.embed,Pi.sub_apply,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring

lemma project (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (x : V ℝ) :
    pc (x 0)*feed m u i 0 + pc (x 1)*feed m u i 1 + pc (x 2)*feed m u i 2 =
      sheet (predicted m u) (shifted m u x) i := by
  simp only [feed,sheet,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [shifted,ribbon,constV,angle,Matrix.vec3_dotProduct,col,map_add,map_mul,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma project_reply (d : Route α (denom h) R) (s : Separate m I q v u)
    (l : Chart q v Q W K) (o : Gives m q u b)
    (j : ∀ i k, Signal R c 0 (drop (Q i k)) (zc (J i k))) (i : ι) (x : V ℝ) :
    Reply R c (sheet (predicted m u) (shifted m u x) i) (tint (J-embed b) x i) := by
  have w := input d s l o j i
  rw [←project]
  have e := (((w 0).mul d (x 0)).add d ((w 1).mul d (x 1))).add d ((w 2).mul d (x 2))
  convert e using 1
  simp only [tint,Matrix.vec3_dotProduct,Inlet.cast,Inlet.embed,Pi.sub_apply]
  ring

end Shoal
