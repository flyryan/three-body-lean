module

public import ThreeBody.ShapeChart

/-! # The closed disk with exactly three missing binary shapes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Complex
variable {z w : ℂ}

/-- The three omitted points correspond to the collisions 12, 23 and 13. -/
def disk : Set ℂ := {w | ‖w‖ ≤ 1 ∧ w ≠ 1 ∧ w ≠ -1 ∧ w ≠ I}

def circle (z : ℂ) : ℂ := (z-I)/(z+I)
def half (w : ℂ) : ℂ := I*(1+w)/(1-w)

lemma denom (hz : 0 ≤ z.im) : z+I ≠ 0 := by
  intro h
  have ht := congrArg Complex.im h
  simp only [add_im,I_im,zero_im] at ht
  linarith

lemma norm_compare (hz : z+I ≠ 0) :
    ‖circle z‖ ≤ 1 ↔ 0 ≤ z.im := by
  rw [circle,norm_div,div_le_one (norm_pos_iff.mpr hz),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,normSq_apply,add_re,add_im,sub_re,sub_im,I_im,I_re]
  constructor <;> intro h <;> linarith only [h]

lemma circle_unit (hz : 0 ≤ z.im) :
    ‖circle z‖ = 1 ↔ z.im = 0 := by
  rw [circle,norm_div,div_eq_iff (norm_pos_iff.mpr (denom hz)).ne',one_mul,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,normSq_apply,add_re,add_im,sub_re,sub_im,I_im,I_re]
  constructor <;> intro h <;> linarith only [h]

lemma denom_inv (hw : w ≠ 1) : half w + I ≠ 0 := by
  intro h
  rw [half,div_add' _ _ _ (sub_ne_zero.mpr (Ne.symm hw)),div_eq_zero_iff] at h
  rcases h with h|h
  · have he : (2:ℂ)*I = 0 := by linear_combination h
    exact (mul_ne_zero two_ne_zero I_ne_zero) he
  exact sub_ne_zero.mpr (Ne.symm hw) h

lemma half_circle (hz : z+I ≠ 0) : half (circle z) = z := by
  have hu : 1-circle z ≠ 0 := by
    rw [circle,sub_div' hz]
    rw [show 1*(z+I)-(z-I) = 2*I by ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hz
  rw [half,div_eq_iff hu,circle]
  field_simp
  ring

lemma circle_half (hw : w ≠ 1) : circle (half w) = w := by
  rw [circle,div_eq_iff (denom_inv hw),half]
  have := sub_ne_zero.mpr (Ne.symm hw)
  field_simp
  ring

lemma circle_mem (hz : z ∈ shapes) : circle z ∈ disk := by
  have hd := denom hz.1
  have h := half_circle hd
  refine ⟨(norm_compare hd).mpr hz.1,?_,?_,?_⟩
  · intro he
    rw [circle,div_eq_iff hd,one_mul] at he
    exact I_ne_zero (by linear_combination -he/2)
  · intro he
    rw [he] at h
    exact hz.2.1 (h.symm.trans (by simp [half]))
  intro he
  have ht : circle (-1) = I := by
    rw [circle,div_eq_iff (denom (by simp))]
    linear_combination -Complex.I_mul_I
  rw [he,← ht,half_circle (denom (by simp))] at h
  exact hz.2.2 h.symm

lemma half_mem (hw : w ∈ disk) : half w ∈ shapes := by
  have ht := circle_half hw.2.1
  refine ⟨(norm_compare (denom_inv hw.2.1)).mp (by rw [ht];exact hw.1),?_,?_⟩
  · intro h
    rw [h] at ht
    exact hw.2.2.1 (ht.symm.trans (by simp [circle]))
  intro h
  rw [h] at ht
  apply hw.2.2.2
  rw [← ht,circle,div_eq_iff (denom (by simp))]
  linear_combination -Complex.I_mul_I

def diskChart : shapes ≃ₜ disk where
  toFun z := ⟨_,circle_mem z.property⟩
  invFun w := ⟨_,half_mem w.property⟩
  left_inv z := Subtype.ext (half_circle (denom z.property.1))
  right_inv w := Subtype.ext (circle_half w.property.2.1)
  continuous_toFun := by
    have hc : Continuous (fun z : shapes => circle z.val) :=
      (continuous_subtype_val.sub continuous_const).div (continuous_subtype_val.add continuous_const)
        (fun z => denom z.property.1)
    exact hc.subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun w : disk => half w.val) :=
      (continuous_const.mul (continuous_const.add continuous_subtype_val)).div
        (continuous_const.sub continuous_subtype_val)
          (fun w => sub_ne_zero.mpr (Ne.symm w.property.2.1))
    exact hc.subtype_mk _

end Edge

end ThreeBody.Release
