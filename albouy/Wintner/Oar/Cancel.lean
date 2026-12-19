module

public import Oar.Roots
public import Oar.Place

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}


open Shadow
def reduced (k a b e : ℝ) : ℝ[X] :=
  (C 4*C a+C e)*tangent (rootTag k)-C 4*(C a-Polynomial.X*C b)

lemma divide (k a b e : ℝ) :
    atom a b (k*a) (k*b) e (rootTag k)=Horizon.curve (rootTag k)*reduced k a b e := by
  simp only [atom,reduced,upper,Horizon.curve,tangent,rootTag,map_mul,map_neg,map_pow,map_ofNat]
  ring

lemma at_pole (t : a≠k) (w : k≠0) {A e : ℝ}
    (v : aeval ((k:ℂ)⁻¹) (reduced k A (a*A) e)=0) : A=0 := by
  simp only [reduced,tangent,rootTag,map_mul,map_sub,map_add,map_one,aeval_C,aeval_X,algR,
    Complex.ofReal_neg,Complex.ofReal_ofNat] at v
  have r : (k:ℂ)≠0 := by exact_mod_cast w
  have s : (a:ℂ)≠k := by exact_mod_cast t
  have f : ((a:ℂ)-k)*A=0 := by
    field_simp at v
    linear_combination v/4
  exact_mod_cast (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr s)

end Oar
