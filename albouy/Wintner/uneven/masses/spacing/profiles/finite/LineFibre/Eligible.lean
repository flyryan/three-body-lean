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


open LineZero
local notation "X₀" => sites u v
local notation "M" => LineGuard.mass m
local notation "D" => point δ t

lemma orient (a : 2<u) (b : u<v) (d : 2≤v-u) (n : ¬LineCensus.PairedOrder m)
    (hc : Central m I Q V₀ U B ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (fr : Oblique U B x y z σ α 0 γ u v)
    (eq : ∀ i,axis B 0 y i=p*X₀ i+shape δ t i) :
    Eligible M u v D ∧ TiltOf M u v D=p/unit δ t := by
  have f:=LineBasis.portrait_family hc flat fr eq
  have cut:=off a b d n hc flat fr eq
  have r:=((f.adjust (inv_ne_zero (unit_ne f.depth))).low (fr.eq hc.inward)).2.1
  simp only [inv_mul_eq_div] at r
  refine ⟨cut,(div_eq_iff cut).mpr ?_⟩
  dsimp only [point]
  linear_combination -4*r

lemma interceptY (w : unit δ t≠0) (c : TiltOf M u v D=p/unit δ t)
    (eq : ∀ i,axis B 0 y i=p*X₀ i+shape δ t i) (i : Label) :
    axis B 0 y i=unit δ t*(template M u v D).2 i := by
  change axis B 0 y i=unit δ t*((TiltOf M u v D • X₀+shape (δ/unit δ t) (t/unit δ t)) i)
  rw [c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,mul_add,←mul_assoc,
    mul_div_cancel₀ _ w]
  fin_cases i <;> simp [shape,mul_div_cancel₀ _ w]

lemma pass {S : Finset (ℝ×ℝ)} (b : Piece M u v l D S)
    (k : Eligible M u v D) (c : TiltOf M u v D=p/unit δ t)
    (f : Family M u v l (σ*LineGuard.factor m/|σ|^3) 0 δ t p (σ*γ)) :
    scalesOf ((σ*LineGuard.factor m/|σ|^3)/unit δ t) l (σ*γ/unit δ t)∈S := by
  have h:=f.adjust (inv_ne_zero (unit_ne f.depth))
  simp only [inv_mul_eq_div] at h
  apply b k
  rw [c]
  exact h

end

end LineFibre
