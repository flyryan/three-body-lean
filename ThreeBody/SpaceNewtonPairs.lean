module

public import ThreeBody.SpaceNewtonRatio

/-! # Pointwise distance and force tests on all three pairs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

/-- R is a positive integer. The position coefficients and inverse-cube
coefficients both carry this same common denominator. -/
def clearance (R : ℕ) (r : ℚ) (q w : Coeff) : Bool :=
  decide (((R:ℚ)*r)^2 ≤ (low q:ℚ) ∧ 0 < low w)

def pairChecks (R : ℕ) (r : ℚ) (l : Lines) (w : Vec) : Bool :=
  let u := directed l
  clearance R r (squareZ u.1) w.1 && clearance R r (squareZ u.2.1) w.2.1 &&
    clearance R r (squareZ u.2.2) w.2.2

def poleCost (R : ℕ) (U : Vec) (p : Coeff) := cost (residual R (squareZ U) p)

def totalCost (R : ℕ) (l : Lines) (w : Vec) : ℕ :=
  let u := directed l
  max (poleCost R u.1 w.1) (max (poleCost R u.2.1 w.2.1) (poleCost R u.2.2 w.2.2))

def model (l : Lines) (w : Vec) : Lines :=
  let u := directed l
  (mulV w.1 u.1,mulV w.2.1 u.2.1,mulV w.2.2 u.2.2)

variable {r : ℚ}

lemma pair_ok (hr : 0 < R) (h : clearance R r (squareZ U) p = true)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (r:ℝ) ≤ ‖(R:ℝ)⁻¹ • vec U x‖ ∧ 0 < low p := by
  unfold clearance at h
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  exact ⟨lower_square hr (by exact_mod_cast h₁) hx,h₂⟩

theorem distances (hr : 0 < R) (h : pairChecks R r l W = true) (hx : x ∈ Icc (0:ℝ) 1) :
    Apart (curve R l x) r := by
  simp only [pairChecks,Bool.and_eq_true] at h
  have he : (r:ℝ) ≤ ‖(curve R (directed l) x).1‖ ∧
      (r:ℝ) ≤ ‖(curve R (directed l) x).2.1‖ ∧
      (r:ℝ) ≤ ‖(curve R (directed l) x).2.2‖ :=
    ⟨(pair_ok hr h.1.1 hx).1,(pair_ok hr h.1.2 hx).1,(pair_ok hr h.2 hx).1⟩
  rw [directed_eq] at he
  exact he

lemma one_force (hr : 0 < R) (h : clearance R r (squareZ U) p = true)
    (hd : 0 < d) (he : d ≤ (r:ℝ)) (hx : x ∈ Icc (0:ℝ) 1) (hc : poleCost R U p ≤ n) :
    ‖pull ((R:ℝ)⁻¹ • vec U x) - ((R:ℝ)^2)⁻¹ • vec (mulV p U) x‖ ≤
      (n:ℝ) / ((R:ℝ)^8*d^2) := by
  obtain ⟨ha,hp⟩ := pair_ok hr h hx
  have hu := reciprocal_error hr hd (he.trans ha) hp hx hc
  rw [mulV_eq,smul_smul]
  rw [smul_smul] at hu
  rwa [show ((R:ℝ)^2)⁻¹ * ev p x = ev p x / R * (R:ℝ)⁻¹ by
    rw [←inv_pow,div_eq_mul_inv]; ring]

theorem force_cost (hr : 0 < R) (h : pairChecks R r l W = true)
    (hd : 0 < d) (he : d ≤ (r:ℝ)) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pulls (curve R l x) - ((R:ℝ)^2)⁻¹ • lines (model l W) x‖ ≤
      (totalCost R l W : ℝ) / ((R:ℝ)^8*d^2) := by
  simp only [pairChecks,Bool.and_eq_true] at h
  let u := curve R (directed l) x
  have hu : pulls (curve R l x) = (pull u.1,pull u.2.1,pull u.2.2) := by
    unfold u
    rw [directed_eq]
    rfl
  rw [hu]
  apply join_bound
  · exact one_force hr h.1.1 hd he hx (le_max_left _ _)
  · exact one_force hr h.1.2 hd he hx (le_max_of_le_right (le_max_left _ _))
  exact one_force hr h.2 hd he hx (le_max_of_le_right (le_max_right _ _))

end Newton

end ThreeBody.Space
