module

public import ThreeBody.ShapeForms

/-! # A dimensionless measure of shape in the three physical positions

The score is 48 times the ordinary area squared, divided by the square
of the sum of squared side lengths. All coefficients are rational.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace ThreeBody.Round
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V Z : Bodies E}

def model : Form := ⟨1,-(1/2),1⟩
def sides (Q : Bodies E) := gram (leftGap Q) (rightGap Q)
def jet (Q V : Bodies E) := variation (leftGap Q) (rightGap Q) (leftGap V) (rightGap V)
def half (Q : Bodies E) := mix (sides Q) model
def score (Q : Bodies E) := 3*(sides Q).det / (half Q)^2
def gain (Q V : Bodies E) := numerator (sides Q) (jet Q V) model
def rate (Q V : Bodies E) := 3*gain Q V / (half Q)^3

lemma half_eq (Q : Bodies E) : half Q = sumSq Q / 2 := by
  change half Q = (‖leftGap Q‖^2+‖rightGap Q‖^2+‖Q.2.2-Q.1‖^2)/2
  rw [← gap_sum,norm_add_sq_real]
  unfold half mix sides model gram
  ring

lemma half_pos (hq : triangle Q) : 0 < half Q := by
  rw [half_eq]
  exact div_pos (sum_pos hq) (by norm_num)

lemma det_pos (hq : triangle Q) : 0 < (sides Q).det := hq

theorem score_eq (hq : triangle Q) :
    score Q = 1 - 2*((d12 Q-d23 Q)^2 + (d23 Q-d13 Q)^2 +
        (d13 Q-d12 Q)^2)/(sumSq Q)^2 := by
  have h := (sum_pos hq).ne'
  unfold score
  rw [half_eq]
  field_simp
  unfold sides Form.det gram sumSq d12 d23 d13
  rw [← gap_sum,norm_add_sq_real]
  unfold leftGap rightGap
  ring

theorem score_range (hq : triangle Q) : 0 < score Q ∧ score Q ≤ 1 := by
  constructor
  · exact div_pos (mul_pos (by norm_num) (det_pos hq)) (sq_pos_of_pos (half_pos hq))
  rw [score_eq hq]
  exact sub_le_self _ (by positivity)

theorem perfect (hq : triangle Q) : score Q = 1 ↔ equilateral Q := by
  rw [score_eq hq,sub_eq_self,div_eq_zero_iff]
  have hd := (sq_pos_of_pos (sum_pos hq)).ne'
  rw [or_iff_left hd]
  constructor
  · intro h
    have hh : (d12 Q-d23 Q)^2 = 0 := by
      linarith only [h,sq_nonneg (d12 Q-d23 Q),sq_nonneg (d23 Q-d13 Q),sq_nonneg (d13 Q-d12 Q)]
    have hk : (d23 Q-d13 Q)^2 = 0 := by
      linarith only [h,sq_nonneg (d12 Q-d23 Q),sq_nonneg (d23 Q-d13 Q),sq_nonneg (d13 Q-d12 Q)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hh),sub_eq_zero.mp (sq_eq_zero_iff.mp hk)⟩
  rintro ⟨h,k⟩
  simp [h,k]

lemma model_eq (he : equilateral Z) :
    (sides Z).a = d12 Z ∧ (sides Z).b = -(d12 Z)/2 ∧ (sides Z).c = d12 Z := by
  change ‖leftGap Z‖^2 = ‖leftGap Z‖^2 ∧
    ⟪leftGap Z,rightGap Z⟫ = -‖leftGap Z‖^2/2 ∧ ‖rightGap Z‖^2 = ‖leftGap Z‖^2
  have h : ‖leftGap Z‖^2 = ‖rightGap Z‖^2 := he.1
  have k : ‖rightGap Z‖^2 = ‖Z.2.2-Z.1‖^2 := he.2
  rw [← gap_sum,norm_add_sq_real] at k
  exact ⟨rfl,by linarith only [h,k],h.symm⟩

lemma model_factor (he : equilateral Z) (Q V : Bodies E) :
    numerator (sides Q) (jet Q V) (sides Z) = d12 Z * gain Q V := by
  obtain ⟨ha,hb,hc⟩ := model_eq he
  simp only [gain,numerator,mix,model,ha,hb,hc]
  ring

end ThreeBody.Round
