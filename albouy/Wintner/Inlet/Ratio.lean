module

public import Inlet.Factor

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
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
omit [Fintype ι] in
lemma dot_embed (a b : Row ι ℝ) (i j : ι) : gap (embed a) i j ⬝ᵥ gap (embed b) i j=
    ↑((a j-a i) ⬝ᵥ (b j-b i)) := by
  simp [gap,Matrix.vec3_dotProduct,embed,Inlet.cast]

lemma product (s : Separate m I q v u) (i j : ι) (t : j≠i) (e : chart m u i j=g) :
    gap (embed u) i j ⬝ᵥ gap (front m u α) i j =
    ↑(size2 u i j)*aeval α (Horizon.tangent g) := by
  have a : gap (front m u α) i j =
      gap (embed u) i j-α • gap (embed (Four.force m u)) i j := by
    simp only [gap,front,Pi.sub_apply,Pi.smul_apply,smul_sub];abel
  rw [a,dotProduct_sub,dotProduct_smul,smul_eq_mul,dot_embed,dot_embed,
    dotProduct_comm (u j-u i) (Four.force m u j-Four.force m u i)]
  have n := Complex.ofReal_ne_zero.mpr (dot_pos (sub_ne_zero.mpr (s.away j i t))).ne'
  subst g
  simp only [chart,profile,Sail.pairs,Horizon.tangent,map_add,map_one,map_mul,aeval_C,aeval_X,
    algR,size2,gap,Complex.ofReal_div,Complex.ofReal_neg]
  field_simp
  ring

lemma ratio :
    2*(gap (front m u α) i j ⬝ᵥ gap J i j) / (↑(size2 u i j)*tangent2 g α)=
      2/tangent2 g α * mark m u α J i j := by
  unfold mark
  rw [div_mul_div_comm,mul_comm (tangent2 g α)]

def multiplier (g : Profile) (α A : ℂ) (N : ℕ) : ℂ :=
  -3*aeval α (Horizon.tangent g)*Tide.number N*A^5*(2/tangent2 g α)^N

lemma multiplier_live (p : Centre g α) (i : A ≠ 0) (N : ℕ) :
    multiplier g α A N ≠ 0 := by
  have k := tangent_ne p.im g
  have j := Tide.nonzero N
  have n := p.slope
  simp [multiplier,k,j,n,i]

end Inlet
