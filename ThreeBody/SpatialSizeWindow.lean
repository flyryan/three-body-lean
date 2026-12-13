module

public import ThreeBody.SpatialClockWindow

/-! # An explicit lower bound for both denominators from the moment of inertia -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

/-- A lower bound for the size between the start and a signed deadline.
This makes no assertion yet that the deadline is reached. -/
def Floor (M : Masses) (e : ℝ) (z : ℝ → Phase) (T a : ℝ) :=
  ∀ t, clock M e z t ∈ Icc (min 0 T) (max 0 T) → a ≤ inertia M (z t)

def clearance (M : Masses) (a : ℝ) := √(a / largeMass M) / 8

lemma clearance_pos (M : Masses) (ha : 0 < a) : 0 < clearance M a :=
  div_pos (Real.sqrt_pos.mpr (div_pos ha (large_pos M))) (by norm_num)

lemma perimeter_of_size (H : Run M e z) (ha : a ≤ inertia M (z t)) :
    8 * clearance M a ≤ R (z t) := by
  rw [clearance,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact Real.sqrt_le_iff.mpr ⟨(H.full _).1.le,(div_le_iff₀' (large_pos M)).mpr
    (ha.trans (H.valid t).above)⟩

def guardSide (M : Masses) (e T d : ℝ) (p : Phase) :=
  let h := (√(1 + capSq M e T d p + T^2))⁻¹
  min h (8*d*h^3)

lemma guardSide_pos (M : Masses) (e T : ℝ) (hd : 0 < d) (p : Phase) :
    0 < guardSide M e T d p := by
  have := capSq_nn M e T d p
  dsimp only [guardSide]
  positivity

lemma guard_forward (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hd : 0 < d) (hp : ∀ u ∈ Icc 0 t, 8*d ≤ R (z u)) :
    guardSide M e T d (z 0) ≤ height (z t) (clock M e z t) ∧
    guardSide M e T d (z 0) ≤ barrier (pack (z t) (clock M e z t)) := by
  have hs := phase_bound H ht hb hd hp
  let h := (√(1 + capSq M e T d (z 0) + T^2))⁻¹
  have h₀ : 0 < h := by
    have := capSq_nn M e T d (z 0)
    unfold h
    positivity
  have hh : h ≤ height (z t) (clock M e z t) := by
    have := sizeSq_nonneg (z t)
    unfold h height
    apply inv_anti₀ (by positivity)
    exact Real.sqrt_le_sqrt (add_le_add (add_le_add_right hs _)
      (pow_le_pow_left₀ (H.clock_nn ht) hb 2))
  refine ⟨(min_le_left _ _).trans hh,?_⟩
  rw [pack_formula]
  exact (min_le_right _ _).trans (mul_le_mul (hp _ ⟨ht,le_rfl⟩)
    (pow_le_pow_left₀ h₀.le hh 3) (by positivity) (H.full _).1.le)

def guardAt (M : Masses) (e T a : ℝ) (p : Phase) :=
  let d := clearance M a
  min (guardSide M e |T| d p) (guardSide M e |T| d (rev p))

lemma guardAt_pos (M : Masses) (e T : ℝ) (ha : 0 < a) (p : Phase) :
    0 < guardAt M e T a p :=
  lt_min (guardSide_pos M e _ (clearance_pos M ha) _) (guardSide_pos M e _ (clearance_pos M ha) _)

end Horizon

end ThreeBody.Space
