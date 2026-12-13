module

public import ThreeBody.SpatialCap
public import ThreeBody.SpatialSphere

/-! # Uniform height and clock estimates from the initial state -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def heightMin (M : Masses) (e T j : ℝ) (p : Phase) :=
  (√(1 + capSq M e T (margin M e T j p) p + T^2))⁻¹

def bound (M : Masses) (e T j : ℝ) (p : Phase) :=
  let h := heightMin M e T j p
  min h (8 * margin M e T j p * h^3)

lemma heightMin_pos (M : Masses) (e T j : ℝ) (p : Phase) :
    0 < heightMin M e T j p := by
  have := capSq_nn M e T (margin M e T j p) p
  unfold heightMin
  positivity

lemma bound_pos (H : Run M e z) (hj : 0 < j) (T : ℝ) :
    0 < bound M e T j (z 0) := by
  have h := heightMin_pos M e T j (z 0)
  have hm := margin_pos H hj T
  dsimp only [bound]
  positivity

lemma pack_formula (p : Phase) (u : ℝ) : barrier (pack p u) = R p * height p u ^ 3 := by
  rw [barrier,pack,R_smul]
  ring

lemma lower (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hj : 0 < j) (he : j = spinFloor (z 0) x y) :
    bound M e T j (z 0) ≤ height (z t) (clock M e z t) ∧
    bound M e T j (z 0) ≤ barrier (pack (z t) (clock M e z t)) := by
  obtain ⟨hr,hs⟩ := bounded H ht hb hj he
  have hh : heightMin M e T j (z 0) ≤ height (z t) (clock M e z t) := by
    have := sizeSq_nonneg (z t)
    unfold heightMin height
    apply inv_anti₀ (by positivity)
    exact Real.sqrt_le_sqrt (add_le_add (add_le_add_right hs _)
      (pow_le_pow_left₀ (H.clock_nn ht) hb 2))
  refine ⟨(min_le_left _ _).trans hh,?_⟩
  rw [pack_formula]
  exact (min_le_right _ _).trans (mul_le_mul hr
    (pow_le_pow_left₀ (heightMin_pos M e T j _).le hh 3)
    (pow_nonneg (heightMin_pos M e T j _).le 3) (H.full _).1.le)

def envelope (M : Masses) (e T j : ℝ) (p : Phase) :=
  min 1 (min (bound M e T j p) (bound M e T j (rev p)))

lemma spin_rev (p : Phase) (x y : E) : spinFloor (rev p) x y = spinFloor p x y := by
  rw [spinFloor,spinFloor,angular_rev,reserve,reserve,neg_sq]

lemma envelope_pos (H : Run M e z) (hj : 0 < j) (T : ℝ) :
    0 < envelope M e T j (z 0) := by
  have hh := bound_pos H.past hj T
  rw [rewind,neg_zero] at hh
  exact lt_min one_pos (lt_min (bound_pos H hj T) hh)

lemma envelope_le (M : Masses) (e T j : ℝ) (p : Phase) :
    envelope M e T j p ≤ 1 := min_le_left _ _

end Horizon

end ThreeBody.Space
