module

public import Shoal.Detect
public import Loom.Expose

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
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
def slope (X Z : ι→ℝ) (i j : ι) := (Z j-Z i)/(X j-X i)
def quotient (X : ι→ℝ) (Z : ι→ℂ) (i j : ι) := (Z j-Z i)/↑(X j-X i)

omit [Fintype ι] in
lemma slope_flip (X Z : ι→ℝ) (i j : ι) : slope X Z i j=slope X Z j i := by
  rw [slope,slope,←neg_sub (Z i),←neg_sub (X i),neg_div_neg_eq]

omit [Fintype ι] in
lemma quotient_embed (x : V ℝ) (u : Row ι ℝ) (X : ι→ℝ) (i j : ι) :
    quotient X (tint (Inlet.embed u) x) i j = ↑(slope X (angle u x) i j) := by
  simp only [slope,quotient,tint,Inlet.embed,Inlet.cast,angle,Matrix.vec3_dotProduct,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div]

omit [Fintype ι] in
lemma planar (c : coordinates x y z) (e : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (i j : ι) :
    gap (Inlet.embed u) i j ⬝ᵥ gap J i j =
      ↑(angle u x j-angle u x i)*(tint J x j-tint J x i) +
      ↑(angle u y j-angle u y i)*(tint J y j-tint J y i) := by
  have q : gap (Inlet.embed u) i j =
      (↑(angle u y j-angle u y i):ℂ) • Inlet.cast y +
      (↑(angle u x j-angle u x i):ℂ) • Inlet.cast x := by
    have h := c (u j-u i) (e j i)
    rw [sub_dotProduct,sub_dotProduct] at h
    funext k
    have t := congrArg Complex.ofReal (congrFun h k)
    simpa only [gap,Inlet.embed,Inlet.cast,angle,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
        smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul] using t
  rw [q,add_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm _ (gap J i j),
    dotProduct_comm _ (gap J i j)]
  simp only [tint,gap,sub_dotProduct,smul_eq_mul]
  rw [add_comm]

end Sill
