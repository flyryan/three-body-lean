module

public import ThreeBody.FlyReturn

/-! # Uniform bounds after restarting the comparison arbitrarily far along a flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def allowance (B : ℝ) := 5 * (2 * (B + (B+1)^2) + 400)

lemma allowance_one (hB : 1 ≤ B) : 1 ≤ allowance B := by
  unfold allowance; linarith only [hB,sq_nonneg (B+1)]

lemma speed_allowance (hB : 1 ≤ B) (hv : ‖speed p‖ ≤ B) :
    speedLimit p ≤ allowance B := by
  unfold allowance speedLimit
  linarith only [hv,hB,sq_nonneg (B+1)]

lemma cost_allowance (he : |energy p| ≤ B) (hv : ‖speed p‖ ≤ B) :
    5 * clockCost p ≤ allowance B := by
  unfold clockCost allowance energyLimit speedLimit
  linarith only [he,pow_le_pow_left₀ (by positivity : 0 ≤ ‖speed p‖+1)
    (add_le_add_left hv 1) 2]

lemma Run.height_line (H : Run z T) (G : Leaving (z 0)) (hL : 1 ≤ L)
    (hC : 5 * clockCost (z 0) ≤ L) (hR : R+20 ≤ height (z 0))
    (ht : t ∈ Icc 0 T) : (R+t)/L ≤ height (z t) := by
  have hh := H.higher G ht
  rw [div_le_iff₀ (zero_lt_one.trans_le hL)]
  linarith only [hR,(H.shorter ht.2).height_gain G ht.1,
    mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right hL (le_trans (by norm_num) G.above)]

theorem Run.envelope (H : Run z T) (G : Leaving (z 0)) (hB : 1 ≤ B)
    (he : |energy (z 0)| ≤ B) (hv : ‖speed (z 0)‖ ≤ B) (hR : R+20 ≤ height (z 0)) :
    Envelope (allowance B) R T z :=
  ⟨H,fun _ h => H.height_line G (allowance_one hB) (cost_allowance he hv) hR h,
    fun _ h => H.root_bound G h,fun _ h => H.rate_bound G h,
    fun _ h => (H.bound_pair G h).1.le,
    fun _ h => (H.velocity_bound G h).trans (speed_allowance hB hv)⟩

def budget (p : Phase) := 2 + energyLimit p + speedLimit p

lemma budget_one (p : Phase) : 1 ≤ budget p := by
  have hv := speedLimit_pos p
  unfold budget energyLimit
  linarith only [hv,sq_nonneg (speedLimit p),abs_nonneg (energy p)]

lemma Run.budget_bounds (H : Run z T) (G : Leaving (z 0)) (ht : t ∈ Icc 0 T) :
    |energy (z t)| < budget (z 0) ∧ ‖speed (z t)‖ < budget (z 0) ∧
      -budget (z 0) ≤ innerEnergy (z t) := by
  rw [H.energy_eq ht]
  have hv : ‖speed (z t)‖ ≤ speedLimit (z 0) := H.velocity_bound G ht
  have hh : |innerEnergy (z t)| ≤ energyLimit (z 0) := H.energy_bound G ht
  have hs := speedLimit_pos (z 0)
  unfold budget
  refine ⟨?_,?_,by linarith only [hs,hh,neg_le_abs (innerEnergy (z t))]⟩
  · unfold energyLimit
    linarith only [hs,sq_nonneg (speedLimit (z 0))]
  unfold energyLimit
  linarith only [hv,sq_nonneg (speedLimit (z 0)),abs_nonneg (energy (z 0))]

end ThreeBody.Release.Escape.Lift
