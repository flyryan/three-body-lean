module

public import Lath.Rise

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma vertical : y ⬝ᵥ z=0 := by
  obtain ⟨i,j,d⟩ := (around p).varied
  have h : (u i-u j) ⬝ᵥ y≠0 := by
    rw [sub_dotProduct]
    simpa only [site,Ridge.diff,angle] using sub_ne_zero.mpr d
  have q : (u i-u j) ⬝ᵥ z =
      (((u i-u j) ⬝ᵥ x)* (z ⬝ᵥ x)+ ((u i-u j) ⬝ᵥ y)*(z ⬝ᵥ y)) :=
    split_dot p.axes (p.flat i j)
  rw [p.flat,dotProduct_comm z x,p.xz,mul_zero,zero_add,dotProduct_comm z y] at q
  exact (mul_eq_zero.mp q.symm).resolve_left h

lemma space (V : V ℝ) :
    V=(V ⬝ᵥ x) • x + (V ⬝ᵥ y) • y+((V ⬝ᵥ z)/(z ⬝ᵥ z)) • z := by
  have e := p.axes (V-((V ⬝ᵥ z)/(z ⬝ᵥ z)) • z) (by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,
      div_mul_cancel₀ _ (dot_pos p.nz).ne',sub_self])
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm z x,p.xz,dotProduct_comm z y,vertical p,smul_zero,
    sub_zero,sub_zero,add_comm] at e
  exact sub_eq_iff_eq_add.mp e

lemma euclidean (V : V ℝ) :
    V ⬝ᵥ V=(V ⬝ᵥ x)^2+(V ⬝ᵥ y)^2+(z ⬝ᵥ z)⁻¹*(V ⬝ᵥ z)^2 := by
  have e := congrArg (fun h=>h ⬝ᵥ V) (space p V)
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm x V,dotProduct_comm y V,dotProduct_comm z V] at e
  simp only [smul_eq_mul,div_eq_mul_inv] at e
  linear_combination e

end Lath
