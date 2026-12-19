module

public import Lath.Field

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

abbrev Slot := Label × Label
def tap (m T W : Label→ℝ) (e : Slot) :=
  -(m e.1*m e.2*(T e.2-T e.1)*(W e.2-W e.1))/(2*link m T T)

lemma tapped (m T W : Label→ℝ) (v : even P) :
    coeff m T (flow m P W) = ∑ e:Slot,tap m T W e * P e.1 e.2 := by
  let r (i j : Label) := m i*T i*(m j*P i j*(W j-W i))/link m T T
  have c : coeff m T (flow m P W) = ∑ i, ∑ j,r i j := by
    simp only [coeff,link,flow,mul_sum,sum_div,r]
  have h : (∑ i, ∑ j,r i j) = ∑ i,∑ j,r j i := sum_comm
  rw [c,Fintype.sum_prod_type]
  apply mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num)
  rw [two_mul,show (∑ i,∑ j,r i j)+(∑ i,∑ j,r i j) =
    (∑ i,∑ j,r i j)+(∑ i,∑ j,r j i) by rw [h],←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [r,tap,v j i,div_eq_mul_inv,mul_inv_rev]
  ring

lemma change (m T W : Label→ℝ) (τ : Equiv.Perm Label) (F : Slot→ℝ) :
    (∑ e:Slot, tap m T W e * F e) =
    (∑ e:Slot,tap m T W (τ e.1,τ e.2) * F (τ e.1,τ e.2)) :=
  (Equiv.sum_comp (τ.prodCongr τ) (fun e:Slot => tap m T W e * F e)).symm

end Lath
