module

public import Shoal.Interpolate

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
def Coherent {E : Type} [CommRing E] (X Y : ι→E) (F : ι×ι→E) :=
  ∀ σ : Label→ι,tri (cut σ X) (cut σ Y) (cut σ (sheet (fun i j=>F (i,j)) Y))=0

lemma Coherent.combine {E : Type} [CommRing E] (X Y : ι→E) (f g : ι×ι→E)
    (p : Coherent X Y f) (q : Coherent X Y g) (r : E) :
    Coherent X Y (fun i=>f i + r*g i) := by
  have h :
      sheet (fun i j=>f (i,j)+r*g (i,j)) Y =
      sheet (fun i j=>f (i,j)) Y + r • sheet (fun i j=>g (i,j)) Y := by
    funext i
    simp only [sheet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,mul_sum,
      sum_add_distrib]
  intro σ
  rw [h,cut_sum,cut_scale,tri_add₃,tri_mul₃,p σ,q σ,mul_zero,zero_add]

lemma mark_sum (J : Row ι ℂ) (m : ι→ℝ) (u : Row ι ℝ) (i j : ι) :
    mark m u α (variation J m u h c) i j =
      mark m u α J i j + c*mark m u α (Inlet.embed (dye m u h)) i j := by
  unfold mark Inlet.gap
  rw [variation,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    add_sub_add_comm,←smul_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,add_div,mul_div_assoc]

lemma Layered.isolate (a : Layered m u x y b g h α J) (φ : ℂ→ℂ→ℂ) :
    Coherent (Inlet.cast (angle u x)) (Inlet.cast (angle u y))
      (fun ij=>if tag m u ij.1 ij.2=g then ↑(grav m u ij.1 ij.2) *
        φ (mark m u α J ij.1 ij.2) (mark m u α (Inlet.embed (dye m u h)) ij.1 ij.2)
      else 0) := by
  let v := fun ij : ι×ι=> if tag m u ij.1 ij.2=g then ↑(grav m u ij.1 ij.2) else (0:ℂ)
  suffices t : Coherent (Inlet.cast (angle u x)) (Inlet.cast (angle u y))
      (fun ij=>v ij * φ (mark m u α J ij.1 ij.2) (mark m u α (Inlet.embed (dye m u h)) ij.1 ij.2)) by
    simpa only [v,ite_mul,zero_mul] using t
  apply interpolate_pair _ (Coherent.combine _ _)
  intro c n σ
  have t := a.2.2 c σ n
  unfold Inlet.moment at t
  simpa only [mark_sum,v,ite_mul,zero_mul] using t

end Shoal
