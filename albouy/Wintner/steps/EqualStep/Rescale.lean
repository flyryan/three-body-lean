module

public import EqualStep.Volume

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

def magnify (ρ d : ℝ) (P : ι → ps) (i : ι) := pc d * PowerSeries.rescale ρ (P i)
def red (ρ γ : ℝ) (J : ι→ι→ps) (i j : ι) := magnify ρ γ (J i) j

lemma magnify_co (n : ℕ) : cf n (magnify ρ d P i)=d*(ρ^n*cf n (P i)) := by
  rw [magnify,PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]

lemma rescale_c (ρ x : ℝ) : PowerSeries.rescale ρ (pc x)=pc x := by
  ext n
  cases n <;> simp

variable [Fintype ι]

lemma scale_pull (g : γ≠0) (i : ι) :
    pull (fun j => ρ*m j/γ) (red ρ γ J) (magnify ρ d P) i =
      pc (d*ρ)*PowerSeries.rescale ρ (pull m J P i) := by
  simp only [pull,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a : pc (ρ*m j/γ)*pc γ = pc ρ * pc (m j) := by
    rw [←map_mul,div_mul_cancel₀ _ g,map_mul]
  simp only [red,magnify,map_mul,map_sub,rescale_c]
  linear_combination
    PowerSeries.rescale ρ (J i j)*pc d*
      (PowerSeries.rescale ρ (P j)-PowerSeries.rescale ρ (P i))*a

lemma Table.resized (a : Table m o ν J U B P) (g : γ≠0)
    (ρ d : ℝ) :
    Table (fun j => ρ*m j/γ) o (ρ*ν) (red ρ γ J) (fun i => d*U i)
      (fun i => d*(ρ*B i)) (magnify ρ d P) := by
  refine ⟨fun i => by rw [magnify_co,a.start,pow_zero,one_mul],
    fun i => by rw [magnify_co,a.offset,pow_one],fun i n w => ?_⟩
  rw [magnify_co,magnify_co,scale_pull g,scale_pull g,←mul_sub,←map_sub,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale,pow_succ]
  linear_combination d*ρ^n*ρ*(a.impulse i n w)

end EqualStep
