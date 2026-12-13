module

public import ThreeBody.EscapePhysical

/-! # The three isosceles circles in observable labeled side lengths -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

open ThreeBody.Uniform
variable {Q : Bodies ℂ} {q w : ℝ → Bodies ℂ}

lemma positive_size (h : Sundman.ordinary Q) : 0 < sizeSq (leftGap Q) (outerGap Q) :=
  size_pos (.inl (norm_pos_iff.mp h.1))

lemma left_square (Q : Bodies ℂ) :
    d13 Q = ‖outerGap Q‖^2 + ⟪leftGap Q,outerGap Q⟫ + ‖leftGap Q‖^2/4 := by
  have he : Q.2.2 - Q.1 = outerGap Q + (1/2:ℝ) • leftGap Q := by
    rw [outerGap,leftGap,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [d13,he,norm_add_sq_real,real_inner_smul_right,real_inner_comm (leftGap Q) (outerGap Q),
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

lemma right_square (Q : Bodies ℂ) :
    d23 Q = ‖outerGap Q‖^2 - ⟪leftGap Q,outerGap Q⟫ + ‖leftGap Q‖^2/4 := by
  have he : Q.2.2 - Q.2.1 = outerGap Q - (1/2:ℝ) • leftGap Q := by
    rw [outerGap,leftGap,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [d23,he,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (leftGap Q) (outerGap Q),
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

lemma size_observed (Q : Bodies ℂ) : sizeSq (leftGap Q) (outerGap Q) = 2*sumSq Q := by
  rw [sizeSq,sumSq,left_square,right_square]
  change _ = 2*(‖leftGap Q‖^2 + _ + _)
  ring

lemma shape_first (Q : Bodies ℂ) : bodyShape Q 0 =
    (2*d12 Q-d13 Q-d23 Q)/sumSq Q := by
  change (3*‖leftGap Q‖^2-4*‖outerGap Q‖^2)/sizeSq (leftGap Q) (outerGap Q) = _
  rw [size_observed,show 3*‖leftGap Q‖^2 - 4*‖outerGap Q‖^2 = 2*(2*d12 Q-d13 Q-d23 Q) by
    rw [left_square,right_square]
    change _ = 2*(2*‖leftGap Q‖^2-_-_)
    ring]
  exact mul_div_mul_left _ _ (by norm_num)

lemma shape_second (Q : Bodies ℂ) : bodyShape Q 1 =
    √3*(d13 Q-d23 Q)/sumSq Q := by
  change (4*√3*⟪leftGap Q,outerGap Q⟫)/sizeSq (leftGap Q) (outerGap Q) = _
  rw [size_observed,show 4*√3*⟪leftGap Q,outerGap Q⟫ = 2*(√3*(d13 Q-d23 Q)) by
    rw [left_square,right_square]
    ring]
  exact mul_div_mul_left _ _ (by norm_num)

/-- The union of the three great circles. The chosen circle is the one
with equal distances to the third body. -/
def isoscelesSet : Set Space3 := {p | ‖p‖ = 1 ∧
  (p 1 = 0 ∨ p 1 = √3 * p 0 ∨ p 1 = -√3 * p 0)}

lemma circle_subset : circle ⊆ isoscelesSet := fun _ hp => ⟨hp.1,.inl hp.2⟩

lemma three_circles (h : Sundman.ordinary Q) :
    bodyShape Q ∈ isoscelesSet ↔ d13 Q = d23 Q ∨ d12 Q = d13 Q ∨ d12 Q = d23 Q := by
  have hs : sumSq Q ≠ 0 := by
    have hu := positive_size h
    rw [size_observed] at hu
    linarith only [hu]
  have hr : √3 ≠ 0 := by positivity
  have hu : ‖bodyShape Q‖ = 1 := shape_unit (positive_size h)
  change (‖bodyShape Q‖ = 1 ∧ _) ↔ _
  rw [hu,eq_self,true_and,shape_second,shape_first,div_eq_zero_iff,mul_eq_zero,
    ← mul_div_assoc,← mul_div_assoc,div_left_inj₀ hs,div_left_inj₀ hs,
    neg_mul,← mul_neg,mul_right_inj' hr,mul_right_inj' hr]
  simp only [hr,hs,false_or,or_false,sub_eq_zero]
  have h1 : d13 Q - d23 Q = 2*d12 Q-d13 Q-d23 Q ↔ d12 Q = d13 Q := by constructor <;> intro h' <;> linarith only [h']
  have h2 : d13 Q - d23 Q = -(2*d12 Q-d13 Q-d23 Q) ↔ d12 Q = d23 Q := by constructor <;> intro h' <;> linarith only [h']
  rw [h1,h2]

theorem Physical.scalene_start (H : Physical M E ε q w) : bodyShape (q 0) ∉ isoscelesSet := by
  rw [three_circles (H.ordinary 0)]
  exact fun he => he.elim H.unequal.2.2 (fun h => h.elim H.unequal.1 H.unequal.2.1)

theorem Physical.close_to_union (H : Physical M E ε q w) (t : ℝ) :
    ∃ p ∈ isoscelesSet, InnerProductGeometry.angle (bodyShape (q t)) p < ε := by
  obtain ⟨p,hp,ha⟩ := H.near t
  exact ⟨p,circle_subset hp,ha⟩

end ThreeBody.Release.Escape
