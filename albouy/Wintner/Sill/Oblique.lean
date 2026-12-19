module

public import Sill.Difference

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
variable (d : Deck m u b L x y z k a)
include d

lemma oblique (t : mixed (tag m u i j)) :
    angle u x j≠angle u x i ∧ angle u y j≠angle u y i := by
  have f : j≠i := by
    rintro rfl
    simp [mixed,tag,profile] at t
  have l : angle u y j≠angle u y i := by
    intro h
    have v := d.rise i j
    rw [h,sub_self,zero_pow (by decide : 2≠0),mul_zero,len_sq] at v
    exact mul_ne_zero (d.offset_ne (tagged m u i j) t)
      (dot_pos (sub_ne_zero.mpr (d.disjoint j i f))).ne' v
  refine ⟨?_,l⟩
  intro h
  rw [which d l,h,sub_self,abs_zero,zero_div] at t
  exact (angle_mixed d.distinct).mp t rfl

lemma oblique_iff : mixed (tag m u i j) ↔
    angle u x j≠angle u x i ∧ angle u y j≠angle u y i := by
  refine ⟨oblique d,?_⟩
  rintro ⟨u,v⟩
  rw [which d v,angle_mixed d.distinct]
  exact div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr u)) (abs_ne_zero.mpr (sub_ne_zero.mpr v))

lemma nontrivial (t : mixed g) (e : tag m u i j=g) :
    1-portionY a k g≠0 ∧ portionY a k g≠0 := by
  subst g
  have o := oblique d t
  constructor
  · intro v
    have r := sizeX d i j
    rw [v,zero_mul] at r
    exact (pow_ne_zero 2 (sub_ne_zero.mpr o.1)) r
  exact div_ne_zero (d.offset_ne (tagged m u i j) t) (sub_ne_zero.mpr d.distinct)

lemma measure {J : Row ι ℂ} (α : ℂ) (i j : ι) :
    Inlet.gap (front m u α) i j ⬝ᵥ Inlet.gap J i j =
      (1-α*a)* ↑(angle u x j-angle u x i)*(tint J x j-tint J x i)+
      (1-α*k)* ↑(angle u y j-angle u y i)*(tint J y j-tint J y i) := by
  have h : ∀ i j,(Four.force m u i-Four.force m u j) ⬝ᵥ z=0 := by
    intro i j
    rw [sub_dotProduct,d.normal,d.normal,sub_self]
  have w : Inlet.gap (front m u α) i j =
      Inlet.gap (Inlet.embed u) i j-α • Inlet.gap (Inlet.embed (Four.force m u)) i j := by
    simp only [Inlet.gap,Inlet.front,Pi.sub_apply,Pi.smul_apply,smul_sub]
    abel
  rw [w,sub_dotProduct,smul_dotProduct,smul_eq_mul,planar d.axes d.flat,planar d.axes h,
    d.first j i,d.rate j i,zero_mul,zero_mul,zero_add,add_zero,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

end Sill
