module

public import Lath.Frame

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

namespace Frame
variable (p : Frame m X Y Z L)
include p

lemma split (V : Label→ℝ) (i j : Label) :
    V i - V j = coeff m X V*(X i-X j) + coeff m Y V*(Y i-Y j) +
      coeff m Z V*(Z i-Z j) := by
  obtain ⟨r,h⟩ := Loom.Gap.shift p.stray V
  obtain ⟨c,d,w⟩ := p.hX.join p.hY h p.base
  have e := p.lose h
  rw [link_sub,sub_eq_zero] at e
  have a := left p.normal p.positiveX w p.zeroX
  have b := right p.normal p.positiveY w p.zeroY
  rw [coeff,link_sub,p.xz,mul_zero,sub_zero] at a
  rw [coeff,link_sub,p.yz,mul_zero,sub_zero] at b
  rw [coeff,coeff,coeff,a,b,e,mul_div_cancel_right₀ _ p.positiveZ.ne']
  have s := w i j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at s
  linear_combination s

lemma reading (T : Label→ℝ) (i : Label) :
    level m T i=coeff m X T*X i+coeff m Y T*Y i+coeff m Z T*Z i := by
  have e : ∑ j,m j*(T i-T j) = ∑ j,m j*(coeff m X T*(X i-X j) +
      coeff m Y T*(Y i-Y j) + coeff m Z T*(Z i-Z j)) :=
    sum_congr rfl fun j _=>congrArg _ (p.split T i j)
  have v := (sum_pos (s:=univ) (f:=m) (fun j _=>p.mass j) ⟨i,mem_univ _⟩).ne'
  simp only [mul_sub,mul_add,mul_left_comm (m _) (coeff _ _ _),sum_add_distrib,
    sum_sub_distrib,←mul_sum,←sum_mul,p.zeroX,p.zeroY,p.zeroZ,mul_zero,sub_zero] at e
  simp only [level]
  field_simp
  linear_combination e

end Frame

end Lath
