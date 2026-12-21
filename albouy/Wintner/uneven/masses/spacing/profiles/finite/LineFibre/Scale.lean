module

public import LineFibre.Width

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Tilt Horizon Set Filter Topology Strait
variable {m : Col} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ u v ν σ p δ t l ω : ℝ}


def profile (m : Col) (l σ ω γ : ℝ) :=
  scalesOf ((σ*LineGuard.factor m/|σ|^3)/ω) l ((σ*γ)/ω)

def lengthAt (m : Col) (l d : ℝ) := LineGuard.factor m*l*Real.sqrt d

lemma recover (k : 0<m 0) (c : 0<l) (a : σ≠0) (w : ω≠0) (r : 0<γ) :
    lengthAt m l (profile m l σ ω γ).1=|σ * |σ| *ω| ∧
    lengthAt m l (profile m l σ ω γ).2=σ * |σ| *(γ*σ) := by
  have f:=LineBasis.scale_pos k
  have z:=abs_pos.mpr a
  let D:=(σ*LineGuard.factor m/|σ|^3)/ω*l
  have j : LineGuard.factor m*l*D⁻¹=σ * |σ| *ω := by
    unfold D
    field_simp
    simp [sq_abs]
  have y : LineGuard.factor m*l*(D⁻¹*(σ*γ/ω))=σ * |σ| *(γ*σ) := by
    rw [←mul_assoc,j]
    field_simp
  have v : 0<σ * |σ| *(γ*σ) := by
    rw [show σ * |σ| *(γ*σ)=σ^2*|σ| *γ by ring]
    positivity
  simp only [profile,scalesOf,lengthAt,Real.sqrt_sq_eq_abs]
  constructor
  · have b:=congrArg abs j
    rwa [abs_mul,abs_of_pos (mul_pos f c)] at b
  · have b:=congrArg abs y
    rwa [abs_mul (LineGuard.factor m*l),abs_of_pos (mul_pos f c),abs_of_pos v] at b

def display (m : Col) (u v l : ℝ) (e w : ℝ×ℝ) : Row Label ℝ :=
  fun i=>![0,lengthAt m l w.1*(LineZero.template (LineGuard.mass m) u v e).2 i,
    lengthAt m l w.2*sites u v i]

end

end LineFibre
