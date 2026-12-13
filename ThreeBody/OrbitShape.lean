module

public import ThreeBody.OrbitUniqueness
public import ThreeBody.ReleaseCongruence

/-! # A scale-free observable for an arbitrary starting triangle -/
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

def difference (Q : Bodies E) := left Q - right Q

lemma difference_smul (Q : Bodies E) (ha : 0 < a) :
    difference (a • Q) = a * difference Q := by
  simp only [difference,left,right,Prod.smul_fst,Prod.smul_snd,← smul_sub,norm_smul,
    Real.norm_of_nonneg ha.le,mul_sub]

lemma cosine_strict (M : Masses) (hq : triangle Q) : |cosine M Q| < 1 := by
  have hs := sq_pos_of_pos (sine_pos M hq)
  nlinarith only [angle M hq,sq_abs (cosine M Q),hs,abs_nonneg (cosine M Q)]

lemma unit_match (M : Masses) (hq : triangle Q) (hv : triangle V)
    (h₁ : ‖x Q‖ = 1) (h₂ : ‖x V‖ = 1)
    (hr : radius M Q = radius M V) (hc : cosine M Q = cosine M V) : SameDistances Q V := by
  have ha := left_square M hq 1
  have hb := right_square M hq 1
  have ha' := left_square M hv 1
  have hb' := right_square M hv 1
  simp only [one_mul] at ha hb ha' hb'
  rw [hr,hc,h₁.trans h₂.symm,← ha'] at ha
  rw [hr,hc,h₁.trans h₂.symm,← hb'] at hb
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ha,h₁.trans h₂.symm,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb⟩

variable [CompleteSpace E]

lemma same_shape (M : Masses) (hq : triangle Q) (hv : triangle V)
    (he : ratio M Q = ratio M V) (hc : cosine M Q = cosine M V) :
    scaledTime M Q = scaledTime M V ∧ remaining M Q = remaining M V ∧
    ‖x Q‖⁻¹ * difference (landing M Q) = ‖x V‖⁻¹ * difference (landing M V) := by
  obtain ⟨D,hd,ht,hp⟩ := normalize M hq
  obtain ⟨D',hd',ht',hp'⟩ := normalize M hv
  have hn := inner_pos hq
  have hn' := inner_pos hv
  have hh : SameDistances (D.q 0) (D'.q 0) := by
    refine unit_match M D.start D'.start D.unit D'.unit ?_ ?_
    · rw [hd,hd',scale_radius _ _ (inv_pos.mpr hn),scale_radius _ _ (inv_pos.mpr hn')]
      simpa only [ratio,div_eq_mul_inv,mul_inv,inv_inv] using congrArg Inv.inv he
    rw [hd,hd',scale_cosine _ _ (inv_pos.mpr hn),scale_cosine _ _ (inv_pos.mpr hn'),hc]
  obtain ⟨hdur,hl,ha,hr⟩ := D.first.determined D'.first hh
  change ‖x (D.q D.T)‖ = ‖x (D'.q D'.T)‖ at ha
  rw [hp,hp',scale_length _ hn,scale_length _ hn'] at ha
  refine ⟨ht.symm.trans (hdur.trans ht'),ha,?_⟩
  rw [← difference_smul _ (inv_pos.mpr hn),← difference_smul _ (inv_pos.mpr hn'),← hp,← hp']
  exact congrArg₂ (· - ·) hl hr

end Far

end ThreeBody.Release
