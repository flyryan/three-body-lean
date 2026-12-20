module

public import EqualStep.Rescale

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

open Tilt Four Strait
variable {ι : Type} {m : ι→ℝ} {o i j : ι} {J : ι→ι→ps} {P L N : ι→ps} {U B : ι→ℝ}
  {σ γ ρ δ β ε α ℓ : ℝ}

open Beam

def metric (w : ℝ) (P L N : ι→ps) (i j : ι) :=
  (P j-P i)^2+(L j-L i)^2+pc w*(N j-N i)^2

lemma mag_sub (d ρ : ℝ) (P : ι→ps) (i j : ι) :
    magnify ρ d P j - magnify ρ d P i =
      pc d*PowerSeries.rescale ρ (P j-P i) := by rw [map_sub,mul_sub];rfl

lemma metric_scaled (ρ d : ℝ) (g : γ≠0) (P L N : ι→ps) (i j : ι) :
    metric (γ^2) (magnify ρ d P) (magnify ρ d L) (magnify ρ (d/γ) N) i j =
      pc d^2*PowerSeries.rescale ρ (dist P L N i j) := by
  have u : pc γ * pc (d/γ)=pc d := by rw [←map_mul,mul_div_cancel₀ _ g]
  rw [metric,mag_sub,mag_sub,mag_sub,map_pow,dist,map_add,map_add,map_pow,map_pow,map_pow]
  rw [←mul_pow,←mul_assoc (pc γ),u]
  ring

lemma metric_law (ρ : ℝ) (g : γ≠0) (r : σ≠0)
    (d : J i j ^ 2 * (dist P L N i j)^3=1) :
    (red ρ (|σ|^3) J i j)^2 *
      (metric (γ^2) (magnify ρ σ⁻¹ P) (magnify ρ σ⁻¹ L)
        (magnify ρ (σ⁻¹/γ) N) i j)^3=1 := by
  rw [metric_scaled _ _ g,red,magnify,mul_pow,mul_pow,mul_mul_mul_comm,←map_pow (PowerSeries.rescale ρ),
    ←map_pow (PowerSeries.rescale ρ),←map_mul (PowerSeries.rescale ρ),d,map_one,mul_one,←map_pow,←map_pow,←map_pow,←map_mul]
  have z : (|σ|^3)^2*((σ⁻¹)^2)^3=1 := by
    rw [←pow_mul,mul_comm (3:ℕ),pow_mul,sq_abs]
    field_simp
  rw [z,map_one]

lemma tri_scaled (ρ α β γ : ℝ) (P L N : ι→ps) (e : Label → ι)
    (k : tri (cut e P) (cut e L) (cut e N) = 0) :
    tri (cut e (magnify ρ α P)) (cut e (magnify ρ β L)) (cut e (magnify ρ γ N))=0 := by
  have u := congrArg (PowerSeries.rescale ρ) k
  simp only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,Beam.cut,map_add,map_sub,
    map_mul,map_zero,mag_sub] at u ⊢
  linear_combination pc α*pc β*pc γ*u

end EqualStep
