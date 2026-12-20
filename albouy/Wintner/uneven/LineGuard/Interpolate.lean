module

public import LineGuard.Signals

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

section
variable {K : Type} [Field K]

def fan2 (a b c d t : K) := a*d^2 + (b-a-c)*d*t + c*t^2
def fan3 (a b c d r t : K) :=
    a*r^3 + ((b-c)/2-d)*r^2*t + ((b+c)/2-a)*r*t^2 + d*t^3
end

variable {X : Vec ℝ}
local notation "M₀" => (gravity m X)
local notation "H₀" => (pair m X)
local notation "D₁" => (shape 1 0)
local notation "D₂" => (shape 0 1)

lemma shape_line (d t : ℝ) : shape d t=d • D₁+t • D₂ := by
  funext i
  fin_cases i <;> simp [shape]

lemma shape_sum : shape 1 1=D₁+D₂ := by rw [shape_line 1 1,one_smul,one_smul]
lemma shape_diff : shape 1 (-1)=D₁+(-1:ℝ) • D₂ := by rw [shape_line 1 (-1),one_smul]

lemma bend_interp : bend X (shape δ t) M₀ =
    fan2 (bend X D₁ M₀) (bend X (shape 1 1) M₀) (bend X D₂ M₀) δ t := by
  rw [shape_line δ t,shape_sum]
  simp only [fan2,bend,map_add,map_smul,bracket_scale₂,bracket_scale₃,bracket_add₂,bracket_add₃]
  ring

lemma knot_interp : knot X (shape δ t) H₀ =
    fan3 (knot X D₁ H₀) (knot X (shape 1 1) H₀) (knot X (shape 1 (-1)) H₀)
      (knot X D₂ H₀) δ t := by
  rw [shape_line δ t,shape_sum,shape_diff]
  simp only [fan3,knot,pair_add,pair_scale,map_add,map_smul,bracket_scale₂,
    bracket_scale₃,bracket_add₂,bracket_add₃]
  ring

set_option maxHeartbeats 2200000 in
lemma obs_interp : obstruction X (shape δ t) M₀ H₀ l =
    fan3 (obstruction X D₁ M₀ H₀ l) (obstruction X (shape 1 1) M₀ H₀ l)
      (obstruction X (shape 1 (-1)) M₀ H₀ l) (obstruction X D₂ M₀ H₀ l) δ t := by
  rw [shape_line δ t,shape_sum,shape_diff]
  simp only [fan3,obstruction,wave,tangent,knot,pair_add,pair_scale,map_add,map_smul,
    bracket_scale₂,bracket_scale₃,bracket_add₂,bracket_add₃,smul_add]
  ring

end LineGuard
