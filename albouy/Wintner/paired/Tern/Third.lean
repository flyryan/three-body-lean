module

public import Tern.Divide

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
lemma row_three (a:All l) : Moor.row (fun t:ℝ => l t/t^3) 3 = row l 0 := by
  have b : (fun t => l t/t^3) = fun t=>l t/t/t/t := by
    ext t
    simp only [div_eq_mul_inv]
    ring
  rw [b,bump (Read.shift (Read.shift a).all).all 2,bump (Read.shift a).all 1,bump a 0]

lemma flat_series (h:δ α=0) : α=pc (cc α) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    have e:=δ_coeff α (k+1)
    rw [h,map_zero] at e
    rw [PowerSeries.coeff_C,ite_eq_right (Nat.succ_ne_zero _)]
    exact (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (by positivity))

lemma carry_three (a:Read l 0) : carry l 3=0 := by
  simp only [carry,lt_self_iff_false,ite_false,Nat.sub_self,row_base a,map_zero]

lemma fix_third (a:Read r₀ 0) (b:Read r₁ 0) (z:Read y₀ 0)
    (x:Jetty.Flow r₀ (fun t=>r₁ t-r₀ t))
    (y:Jetty.Flow r₁ (fun t=>y₀ t/t^3)) :
    row r₀ 3 = pc (cc (row r₀ 3)) := by
  have e:=motion b.all z.all.delay.all y 3
  rw [row_three z.all,row_base z,carry_three b,
     show (pc ((3:ℕ)/3:ℝ))=1 by norm_num] at e
  have u:row r₁ 3=0:=by
    apply Moor.positive (B:=1)
    · linear_combination -e
    simp
  have g:=motion a.all (b.sub a).all x 3
  rw [row_sub b.all a.all,carry_three a,show (pc ((3:ℕ)/3:ℝ))=1 by norm_num,u] at g
  apply flat_series
  linear_combination -g

end Tern
