module

public import ThreeBody.SpaceTightNorm

/-! # A local Euclidean error factor below twenty-five twenty-fourths -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Steps
variable {M : Masses} {e s t u : ℝ} {z : ℝ → Phase} {v w : ℝ → Sphere}
  {A B : Sphere} {N j m p : ℕ} {angles : ℕ → ℝ} {Y : ℕ → Sphere}

lemma half_short {δ : ℝ} (hd : 0 < δ) (hu : |u| ≤ 1/2) :
    |expanded δ u| ≤ (9/16)*δ := by
  have hu' : |u| < 1 := hu.trans_lt (by norm_num)
  have hh : (1:ℝ)/2 ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hl : Real.log 3 ≤ 9/8 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/8) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hx {x : ℝ} (hx : |x| < 1) (hx' : x ≤ 1/2) : expanded δ x ≤ (9/16)*δ := by
    apply ((expanded_strict hd).monotoneOn (abs_lt.mp hx) hh hx').trans
    rw [expanded,show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num]
    linarith only [mul_le_mul_of_nonneg_left hl hd.le]
  refine abs_le.mpr ⟨?_,hx hu' (abs_le.mp hu).2⟩
  rw [←neg_le_neg_iff,neg_neg,←expanded_neg]
  exact hx (by rwa [abs_neg]) (neg_le.mpr (abs_le.mp hu).1)

lemma Bounded.increment (hv : Bounded M e v) (hw : Bounded M e w)
    (ht : |t| ≤ (9/16)*width M e) :
    ‖(v t - w t) - (v 0 - w 0)‖ ≤ (2187/159952:ℝ) * ‖v 0 - w 0‖ := by
  let K := 486 * fieldWeight M e
  let b := (20480/19994:ℝ) * ‖v 0 - w 0‖
  let I := Icc (-width M e) (width M e)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (fieldWeight_pos _ _).le
  have hb : 0 ≤ b := by unfold b; positivity
  have h₀ := width_pos M e
  have h1 : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr h₀.le,h₀.le⟩
  have h2 : t ∈ I := abs_le.mp (ht.trans (by linarith only [h₀]))
  have hf : ∀ x ∈ I, HasDerivWithinAt (fun a => v a - w a)
      (sphereField M e (v x) - sphereField M e (w x)) I x :=
    fun x _ => ((hv.deriv x).sub (hw.deriv x)).hasDerivWithinAt
  have hl : ∀ x ∈ I, ‖sphereField M e (v x) - sphereField M e (w x)‖ ≤ K*b :=
    fun x hx => (sphereField_lip (hv.bound x) (hw.bound x)).trans
      (mul_le_mul_of_nonneg_left (hv.short hw (abs_le.mpr hx)) hK)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hl (convex_Icc _ _) h1 h2
  rw [sub_zero,Real.norm_eq_abs] at h
  apply (h.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg hK hb))).trans_eq
  have hw' := fieldWeight_pos M e
  unfold K b width
  field_simp
  ring

theorem Bounded.dev_step (hv : Bounded M e v) (hw : Bounded M e w)
    (ht : |t| ≤ (9/16)*width M e) :
    dev (v t - w t) ≤ (1+3*(2187/159952:ℝ)) * dev (v 0 - w 0) := by
  have hi := hv.increment hw ht
  have he := hi.trans (mul_le_mul_of_nonneg_left (block_dev _) (by norm_num))
  rw [add_mul,one_mul,add_comm, mul_assoc]
  have h := dev_triangle (v t-w t) (v 0-w 0) 0
  rw [sub_zero,sub_zero] at h
  exact h.trans (add_le_add ((dev_block _).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))) le_rfl)

end Steps

end ThreeBody.Space
