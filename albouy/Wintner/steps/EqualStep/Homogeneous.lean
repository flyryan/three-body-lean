module

public import EqualStep.Start

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


variable {W ε k : ℝ}

lemma metric_change (P L N : Label→ps) (e : ε^2=1) (h : k≠0) (i j : Label) :
    metric (k^2*W) (magnify k 1 P) (magnify k ε L) (magnify k k⁻¹ N) i j =
      PowerSeries.rescale k (metric W P L N i j) := by
  rw [metric,mag_sub,mag_sub,mag_sub,metric]
  have r : pc (k^2*W)*((pc k⁻¹)^2)=pc W := by
    rw [←map_pow,←map_mul,show (k^2*W)*(k⁻¹^2)=W by field_simp]
  simp only [map_add,map_pow (PowerSeries.rescale k),map_mul (PowerSeries.rescale k),
    rescale_c,map_one,one_mul,mul_pow,←map_pow pc ε,e,←mul_assoc (pc (k^2*W)),r]

lemma scale_table (k d : ℝ) {U B : Label→ℝ}
    (h : Table (wt s r) 0 (s*radial r) J U B P) :
    Table (wt (k*s) r) 0 (k*s*radial r) (red k 1 J)
      (fun i => d*U i) (fun i => d*(k*B i)) (magnify k d P) := by
  have v:=h.resized one_ne_zero k d
  have a : (fun i => k*wt s r i/(1:ℝ))=wt (k*s) r := by
    funext i
    simp [wt,mul_assoc]
  rwa [a,←mul_assoc] at v

lemma shape_change (f δ t : ℝ) (i : Label) :
    shape (f*δ) (f*t) i=f*shape δ t i := by
  fin_cases i <;> simp [shape]

theorem Script.change (v : Script r s β δ t p W J P L N) (e : ε^2=1) (h : k≠0) :
    Script r (k*s) (ε*β) (ε*k*δ) (ε*k*t) (ε*k*p) (k^2*W) (red k 1 J)
      (magnify k 1 P) (magnify k ε L) (magnify k k⁻¹ N) := by
  refine ⟨?_,?_,?_,?_,?_,tri_scaled _ _ _ _ _ _ _ _ v.flat⟩
  · have j : (fun i => ε*β*shape (ε*k*δ) (ε*k*t) i)=
        fun i => (1:ℝ)*(k*(β*shape δ t i)) := by
      funext i
      rw [shape_change]
      linear_combination β*k*shape δ t i*e
    rw [j]
    simpa only [one_mul] using scale_table k 1 v.first
  · have j : (fun i => ε*k*p*idx i+shape (ε*k*δ) (ε*k*t) i)=
        fun i => ε*(k*(p*idx i+shape δ t i)) := by
      funext i
      rw [shape_change]
      ring
    rw [j]
    simpa only [mul_zero] using scale_table k ε v.second
  · simpa only [mul_zero,inv_mul_cancel_left₀ h] using scale_table k k⁻¹ v.third
  · intro i j
    rw [red,magnify_co,v.start,one_mul,pow_zero,one_mul]
  · intro i j u
    rw [metric_change _ _ _ e h,red,magnify,map_one,one_mul,←map_pow,←map_pow,←map_mul,
      v.law i j u,map_one]

end EqualStep
