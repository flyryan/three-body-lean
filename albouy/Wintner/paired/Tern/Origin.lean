module

public import Tern.Horizontal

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
variable {f₀ : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
open Quay

/-- A position difference with the first three rows erased
has a true third-order limit in physical units. -/
lemma third_limit (p:Bare l 0):
    Tendsto (fun s=>s^3*l s) atTop (𝓝 (cc (row l 3))):=by
  have a:=p.start.all
  have e:=((Erased.one (row_base p.start)).add p.next).add p.last
  have j (i:ℕ) (h:i<3):Moor.seq l i=0:=by
    have b:=repr_bound a i
    ext k
    rcases k with _|k
    · have y:=congrArg (PowerSeries.coeff (R:=ℝ) 0) (e i h)
      simpa only [Moor.row,PowerSeries.coeff_mk,Nat.mul_zero,Nat.add_zero,map_zero,
        Polynomial.coeff_zero] using y
    rw [Polynomial.coeff_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have h:Moor.seq l 3=Polynomial.C (cc (row l 3)):=by
    have b:=repr_bound a 3
    ext k
    rcases k with _|(_|k)
    · rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Moor.row,
        PowerSeries.coeff_mk,Polynomial.coeff_C_zero]
    · have n:=congrArg (PowerSeries.coeff (R:=ℝ) 1) (e 0 (by decide))
      simpa [Moor.row] using n
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.coeff_C]
    simp
  have t:=(repr_fits a 3).rem
  have u (s:ℝ):Horizon.cut (Moor.seq l) 3 s=cc (row l 3)/s^3:=by
    rw [Horizon.cut,Finset.sum_eq_single_of_mem 3 (by simp),h,Polynomial.eval_C]
    intro i b v
    rw [j i (by simp only [Finset.mem_range] at b; omega),Polynomial.eval_zero,zero_div]
  unfold Tiny at t
  have y:=t.add (tendsto_const_nhds (x:=cc (row l 3)))
  rw [zero_add] at y
  refine y.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s b
  rw [u]
  field_simp
  ring

lemma Zip.third_limit_zero (p:Zip r₀ r₁ α 0):
    Tendsto (fun s=>s^3*(r₀ s-r₁ s)) atTop (𝓝 0):=by
  have x:Bare (fun s=>r₀ s-r₁ s) 0:=by
    refine ⟨by simpa only [sub_self] using p.left.sub p.right,?_,?_⟩
    · rw [row_sub p.left.all p.right.all,p.next,sub_self]
    rw [row_sub p.left.all p.right.all,p.last,sub_self]
  have z:=third_limit x
  rwa [row_sub p.left.all p.right.all,p.diff,map_zero] at z

end Tern
