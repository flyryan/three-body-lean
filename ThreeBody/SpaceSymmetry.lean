module

public import ThreeBody.SpaceFiber
public import ThreeBody.SpatialScale

/-! # Reversal and all three circle symmetries preserve the physical clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma sizeSq_rev (p : Phase) : sizeSq (rev p) = sizeSq p := by
  rw [sizeSq,sizeSq,R_rev]
  simp only [rev_apply,Prod.fst_neg,Prod.snd_neg,norm_neg]

lemma sizeSq_neg (p : Phase) : sizeSq (-p) = sizeSq p := by
  simp only [sizeSq,R,r₁,r₂,r₃,Prod.fst_neg,Prod.snd_neg,norm_neg]

lemma sizeSq_rotate (g : Turns) (p : Phase) : sizeSq (rotate g p) = sizeSq p := by
  rw [sizeSq,sizeSq,R_rotate]
  simp only [rotate_apply,turnTriple,turn_norm]

lemma rateR_rev (p q : Phase) : rateR (rev p) (rev q) = rateR p q := rfl

lemma rateR_neg (p q : Phase) : rateR p (-q) = -rateR p q := by
  simp only [rateR,Prod.fst_neg,Prod.snd_neg,inner_neg_right]
  ring

lemma rateR_rotate (g : Turns) (p q : Phase) : rateR (rotate g p) (rotate g q) = rateR p q := by
  simp only [rateR,rotate_apply,turnTriple,turn_inner]

lemma leak_rev (M : Masses) (e : ℝ) (p : Phase) : leak M e (rev p) = -leak M e p := by
  rw [leak,leak,field_rev,rateR_neg,rateR_rev,R_rev,neg_div]

lemma leak_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    leak M e (rotate g p) = leak M e p := by
  rw [leak,leak,field_rotate,rateR_rotate,R_rotate]

lemma weight_rev (M : Masses) (e : ℝ) (p : Phase) : weight M e (rev p) = weight M e p := by
  rw [weight,weight,field_rev,sizeSq_neg,sizeSq_rev,leak_rev,neg_sq,vol_rev]

lemma weight_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    weight M e (rotate g p) = weight M e p := by
  rw [weight,weight,field_rotate,sizeSq_rotate,leak_rotate,vol_rotate]

lemma β_rev (M : Masses) (e : ℝ) (p : Phase) : β M e (rev p) = β M e p := by
  rw [β,β,weight_rev]

lemma β_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    β M e (rotate g p) = β M e p := by
  rw [β,β,weight_rotate]

theorem flow_rev (M : Masses) (e : ℝ) (p : Phase) : flow M e (rev p) = -rev (flow M e p) := by
  rw [flow,flow,field_rev,β_rev,smul_neg,rev_smul]

theorem flow_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    flow M e (rotate g p) = rotate g (flow M e p) := by
  rw [flow,flow,field_rotate,β_rotate,map_smul]

theorem tick_rev (M : Masses) (e : ℝ) (p : Phase) : tick M e (rev p) = tick M e p := by
  rw [tick,tick,β_rev,vol_rev]

theorem tick_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    tick M e (rotate g p) = tick M e p := by
  rw [tick,tick,β_rotate,vol_rotate]

end ThreeBody.Space
