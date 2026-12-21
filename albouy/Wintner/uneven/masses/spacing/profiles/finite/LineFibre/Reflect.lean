module

public import LineFibre.Width

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open LineNormal Tilt

def flipMap (b : ℝ) : Tilt.V ℝ →ₗ[ℝ] Tilt.V ℝ where
  toFun w:= ![w 0,b*w 1,w 2]
  map_add' x y := by funext i;fin_cases i <;> simp [mul_add]
  map_smul' c x := by funext i;fin_cases i <;> simp [mul_left_comm]

def flip (b : ℝ) := (flipMap b).toContinuousLinearMap

lemma formula (b : ℝ) (w : Tilt.V ℝ) : flip b w=![w 0,b*w 1,w 2] := rfl

lemma keeps {b : ℝ} (d : b*b=1) (w : Tilt.V ℝ) : len (flip b w)=len w := by
  rw [len,len,formula,Matrix.vec3_dotProduct,Matrix.vec3_dotProduct]
  simp only [Matrix.cons_val,mul_mul_mul_comm b (w 1) b,
    d,one_mul]

def reverseY (S : Shift) (b : ℝ) (d : b*b=1) : Shift where
  c:=S.c
  pos:=S.pos
  R:=(flip b).comp S.R
  rigid w:= (keeps d _).trans (S.rigid w)
  delay:=S.delay
  base:=flip b S.base
  drift:=flip b S.drift

lemma reverseV (S : Shift) {b : ℝ} (d : b*b=1) (U : Row Label ℝ) (i : Label) :
    (reverseY S b d).vel U i=flip b (S.vel U i) := by
  simp only [Shift.vel,Shift.send,reverseY,ContinuousLinearMap.comp_apply,map_add,map_smul]

lemma reverseB (S : Shift) {b : ℝ} (d : b*b=1) (m : Col) (U B : Row Label ℝ)
    (i : Label) :
    (reverseY S b d).intercept m U B i=flip b (S.intercept m U B i) := by
  simp only [Shift.intercept,reverseY,ContinuousLinearMap.comp_apply,map_add,map_smul]

lemma signs (x : ℝ) : ∃ b : ℝ,b*b=1 ∧ b*x=|x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h]⟩
  exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩

end

end LineFibre
