module

public import Horizon.Acceleration

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

lemma grav_scale (m : Label → ℝ) (q : ℝ → Row Label ℝ) {t : ℝ} (e : 0<t) :
    grav m (atScale q t)=(t^3) • grav m (q t) := by
  ext i j
  have g : atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) := (smul_sub t⁻¹ (q t j) (q t i)).symm
  simp only [grav,g,norm_scale _ (inv_pos.mpr e),mul_inv_rev,inv_inv,Pi.smul_apply,smul_eq_mul]
  ring

lemma rate_scale (m : Label → ℝ) (q v : ℝ → Row Label ℝ) {t : ℝ} (e : 0<t) :
    rate m (atScale q t) (v t)=(t^4) • rate m (q t) (v t) := by
  ext i j
  have g : atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) := (smul_sub t⁻¹ (q t j) (q t i)).symm
  simp only [rate,g,norm_scale _ (inv_pos.mpr e),mul_inv_rev,inv_inv,dotProduct_smul,
    Pi.smul_apply,smul_eq_mul]
  field_simp

def signal {R : Type} [CommRing R] (l : R) (D E : Kernel R) (x y z a b c : V R) :=
  weighted l x y z a b c (act D x) (act D y) (act D z)
    (act D a+act E x) (act D b+act E y) (act D c+act E z)

lemma signal_restrict {R : Type} [CommRing R] (D E : Kernel R) (x y a : V R) (s : R) :
    signal 0 D E x (s • y) y a y 0=4*tri a y (act D y) + tri x y (act E y) := by
  rw [signal,act_nil,zero_add,act_scale E,weighted_restrict]

lemma signal_shift (m : Label → ℝ) (q v : ℝ → Row Label ℝ)
    {t : ℝ} (e : 0<t) (x y z : V ℝ) :
    signal (1/t) (grav m (atScale q t)) (rate m (atScale q t) (v t))
      (row (atScale q t) x) (row (atScale q t) y) (row (q t) z)
      (row (v t) x) (row (v t) y) (t • row (v t) z) =
    weighted (1/t) (t⁻¹ • row (q t) x) (t⁻¹ • row (q t) y) (row (q t) z)
      (row (v t) x) (row (v t) y) (t • row (v t) z)
      (t^2 • row (force m (q t)) x) (t^2 • row (force m (q t)) y)
      (t^3 • row (force m (q t)) z)
      (t^3 • jerk m (q t) (v t) x) (t^3 • jerk m (q t) (v t) y)
      (t^4 • jerk m (q t) (v t) z) := by
  rw [signal,grav_scale m q e, rate_scale m q v e]
  have a : t⁻¹*t^3=t^2 := by field_simp
  have b : t⁻¹*t^4=t^3 := by field_simp
  have c : t*t^3=t^4 := by ring
  simp only [atScale,row_scale_left,act_kernel,act_scale,smul_smul,a,b,c,jerk,applied,smul_add]

end Horizon
