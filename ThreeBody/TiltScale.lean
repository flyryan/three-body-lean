module

public import ThreeBody.TiltFamily
public import ThreeBody.ChangeScale

/-! # From any initial separation to the unit-separation chart -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

def ratio (M : Masses) (Q : Bodies E) := ‖x Q‖ / radius M Q

lemma ratio_pos (M : Masses) (hq : triangle Q) : 0 < ratio M Q :=
  div_pos (inner_pos hq) (radius_pos M hq)

lemma scale_x (Q : Bodies E) (a : ℝ) : x (a • Q) = a • x Q := by
  simp only [x,rightGap,Prod.smul_fst,Prod.smul_snd,smul_sub]

lemma scale_y (M : Masses) (Q : Bodies E) (a : ℝ) : y M (a • Q) = a • y M Q := by
  simp only [y,Prod.smul_fst,Prod.smul_snd,scale_x]
  module

lemma scale_radius (M : Masses) (Q : Bodies E) (ha : 0 < a) :
    radius M (a • Q) = a * radius M Q := by
  rw [radius,scale_y,norm_smul,Real.norm_of_nonneg ha.le,radius,mul_div_assoc]

lemma scale_length (Q : Bodies E) (ha : 0 < a) : ‖x (a⁻¹ • Q)‖ = ‖x Q‖/a := by
  rw [scale_x,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,div_eq_inv_mul]

lemma scale_cosine (M : Masses) (Q : Bodies E) (ha : 0 < a) :
    cosine M (a • Q) = cosine M Q := by
  rw [cosine,scale_x,scale_y,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_of_nonneg ha.le,cosine]
  rw [← mul_assoc, mul_mul_mul_comm a ‖x Q‖ a, mul_div_mul_left _ _ (mul_pos ha ha).ne']

lemma scale_ordinary (Q : Bodies E) (ha : 0 < a) :
    Sundman.ordinary (a • Q) ↔ Sundman.ordinary Q := by
  simp only [Sundman.ordinary,Gaps.regular,← smul_add,leftGap,rightGap,Prod.smul_fst,
    Prod.smul_snd,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,mul_pos_iff_of_pos_left ha]

open Slice
variable [CompleteSpace E]

def remaining (M : Masses) (Q : Bodies E) := ‖x (landing M Q)‖ / ‖x Q‖
def scaledTime (M : Masses) (Q : Bodies E) := horizon M Q / factor ‖x Q‖

lemma normalize (M : Masses) (hq : triangle Q) :
    ∃ D : ReleaseData E M, D.q 0 = ‖x Q‖⁻¹ • Q ∧ D.T = scaledTime M Q ∧
      D.q D.T = ‖x Q‖⁻¹ • landing M Q := by
  obtain ⟨q,v,h₀,H,hf⟩ := landing_spec M hq
  have ha := inner_pos hq
  have ht := div_pos H.time (factor_pos ha)
  have he : factor ‖x Q‖ * scaledTime M Q = horizon M Q :=
    mul_div_cancel₀ _ (factor_pos ha).ne'
  have hw : FirstContact M (factor ‖x Q‖ * scaledTime M Q) q v := by rwa [he]
  have hi : unscale ‖x Q‖ q 0 = ‖x Q‖⁻¹ • Q := by rw [unscale,mul_zero,h₀]
  have hd : ‖x (unscale ‖x Q‖ q 0)‖ = 1 := by rw [hi,scale_length _ ha,div_self ha.ne']
  refine ⟨⟨_,_,_,scaled_first ha ht hw,hd⟩,hi,rfl,?_⟩
  change unscale ‖x Q‖ q (scaledTime M Q) = _
  rw [unscale,he,hf]

end Far

end ThreeBody.Release
