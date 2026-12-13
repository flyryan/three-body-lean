module

public import ThreeBody.MarkedFall

/-! # A release from a fixed line stays on it, including its velocity -/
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

namespace Flat
open Submodule
variable {z w : ℝ → State E} {R B : ℝ → Form} {e f : E}

def nearGap (e : E) (Q : Bodies E) := ⟪e,leftGap Q⟫
def farGap (e : E) (Q : Bodies E) := ⟪e,rightGap Q⟫
def width (e : E) (Q : Bodies E) := ⟪e,Q.2.2-Q.1⟫

lemma width_eq (e : E) (Q : Bodies E) : width e Q = nearGap e Q + farGap e Q := by
  rw [width,← gap_sum,inner_add_right];rfl

def Along (e : E) (Q : Bodies E) :=
  leftGap Q = nearGap e Q • e ∧ rightGap Q = farGap e Q • e

lemma Along.outer (h : Along e Q) : Q.2.2-Q.1 = width e Q • e := by
  rw [width_eq,add_smul,← h.1,← h.2,gap_sum]

lemma unit_axis (hp : Hill.positive (distances Q)) (hm : between .two (distances Q)) :
    ∃ e, ‖e‖ = 1 ∧ Along e Q ∧ 0 < nearGap e Q ∧ 0 < farGap e Q := by
  let a := leftGap Q
  let b := rightGap Q
  have ha : 0 < ‖a‖ := hp.1
  have hb : 0 < ‖b‖ := hp.2.1
  have hc : ‖a‖+‖b‖ = ‖a+b‖ := by rw [show a + b = _ from gap_sum Q];exact hm
  have hd : ⟪a,b⟫ = ‖a‖*‖b‖ := by
    have hw := congrArg (· ^ 2) hc
    rw [norm_add_sq_real] at hw
    linarith only [hw]
  let e := ‖a‖⁻¹ • a
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ ha.ne']
  have hi : nearGap e Q = ‖a‖ := by
    change ⟪‖a‖⁻¹ • a,a⟫ = ‖a‖
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have hj : farGap e Q = ‖b‖ := by
    change ⟪‖a‖⁻¹ • a,b⟫ = ‖b‖
    rw [real_inner_smul_left,hd]
    field_simp
  refine ⟨e,he,⟨?_,?_⟩,hi.symm ▸ ha,hj.symm ▸ hb⟩
  · rw [hi];exact (smul_inv_smul₀ ha.ne' a).symm
  rw [hj]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have hv : ⟪b,e⟫ = ‖b‖ := by rw [real_inner_comm];exact hj
  change ‖b - ‖b‖ • e‖^2 = 0
  rw [norm_sub_sq_real,real_inner_smul_right,hv,norm_smul,he,Real.norm_of_nonneg (norm_nonneg _)]
  ring

lemma fixed_along (he : ‖e‖ = 1) (U : E ≃ₗᵢ[ℝ] E)
    (hU : U = (ℝ ∙ e).reflection) (a : E) (h : placeAt U a Q = Q) : Along e Q := by
  have hl : (ℝ ∙ e).reflection (leftGap Q) = leftGap Q := by rw [← hU,← place_left U a,h]
  have hr : (ℝ ∙ e).reflection (rightGap Q) = rightGap Q := by rw [← hU,← place_right U a,h]
  obtain ⟨b,hb⟩ := mem_span_singleton.mp ((reflection_eq_self_iff _).mp hl)
  obtain ⟨c,hc⟩ := mem_span_singleton.mp ((reflection_eq_self_iff _).mp hr)
  simp [Along,nearGap,farGap,← hb,← hc,real_inner_smul_right,he]

lemma from_axis (H : Marked M h T F z R) (he : ‖e‖ = 1) (ha : Along e (z 0).1)
    (ht : t ∈ Icc 0 T) : Along e (z t).1 ∧ Along e (z t).2 := by
  let U := (ℝ ∙ e).reflection
  let Q := (z 0).1
  let a := Q.1 - U Q.1
  have h₁ : U (leftGap Q) = leftGap Q :=
    reflection_mem_subspace_eq_self (mem_span_singleton.mpr ⟨_,ha.1.symm⟩)
  have h₂ : U (rightGap Q) = rightGap Q :=
    reflection_mem_subspace_eq_self (mem_span_singleton.mpr ⟨_,ha.2.symm⟩)
  have hs : placeAt U a Q = Q := by
    simp only [leftGap,rightGap,map_sub] at h₁ h₂
    unfold placeAt a
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · abel
    · rw [sub_eq_iff_eq_add.mp h₁];abel
    rw [sub_eq_iff_eq_add.mp h₂,sub_eq_iff_eq_add.mp h₁];abel
  let w (t : ℝ) := (placeAt U a (z t).1,placeAt U 0 (z t).2)
  have hw : FlowPiece (field M) regular T w := by
    intro t hu
    have hg := H.flow _ hu
    constructor
    · change Sundman.ordinary (placeAt U a (z t).1)
      rw [ordinary_iff,distances_eq.mpr (place_distances _ _ _)]
      exact H.positive hu
    change HasDerivAt w (placeAt U 0 (z t).2, M.accel (placeAt U a (z t).1)) _
    rw [place_accel]
    exact (place_motion U a hg.2.fst).prodMk (place_motion U 0 hg.2.snd)
  have h₀ : w 0 = z 0 := Prod.ext hs (by simp [w,H.still,placeAt])
  have h' := hw.same H.flow (fun _ h => field_regular M h) h₀ ht
  exact ⟨fixed_along he U rfl a (congrArg Prod.fst h'),fixed_along he U rfl 0 (congrArg Prod.snd h')⟩

end Flat

end Edge

end ThreeBody.Release
