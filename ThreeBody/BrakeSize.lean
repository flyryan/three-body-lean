module

public import ThreeBody.LastInertia
public import ThreeBody.BrakeTriple

/-! # The final inward derivative distinguishes binary from triple collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

lemma surviving_pair (F : Gaps) (h : ¬ Coincide Q) :
    ∃ i, 0 < F.frame.sep (F.project Q).1 (F.project Q).2 i := by
  by_contra! he
  have hz (i : Fin 3) := le_antisymm (he i) (norm_nonneg _)
  obtain ⟨ha,hb,_⟩ := measured F Q
  rw [hz,mul_zero] at ha hb
  exact h ⟨(sub_eq_zero.mp (norm_eq_zero.mp ha)).symm,(sub_eq_zero.mp (norm_eq_zero.mp hb)).symm⟩

theorem Contact.last_size (H : Contact M T q v) :
    ∃ s : ℝ, HasDerivWithinAt (fun t => M.spread (q t)) s (Iic T) T ∧
      (Coincide (q T) → s = 0) ∧ (¬ Coincide (q T) → s < 0) := by
  obtain ⟨F,h⟩ := M.exists_euler
  let P := massColumns F q v
  have A := H.arc h
  refine ⟨2*(Brake.cost F.frame P T + P.h F.frame 0*T),?_,?_,?_⟩
  · simp_rw [M.spread_eq h]
    exact A.end_deriv
  · intro ht
    have hx : P.x T = 0 ∧ P.y T = 0 := by
      simp [P,massColumns,Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap,ht.1,ht.2]
    have hz : Brake.cost F.frame P T + P.h F.frame 0*T = 0 := by
      apply tendsto_nhds_unique A.fixed_end
      apply tendsto_const_nhds.congr'
      filter_upwards with u
      change 0 = (P.tensor u).Q (P.x T) (P.y T)
      simp [hx.1,hx.2,Form.Q]
    rw [hz,mul_zero]
  intro ht
  exact mul_neg_of_pos_of_neg (by norm_num) (A.end_negative (surviving_pair F ht))

theorem Contact.last_negative (H : Contact M T q v) (h : ¬ Coincide (q T)) :
    ∃ s : ℝ, s < 0 ∧ HasDerivWithinAt (fun t => M.spread (q t)) s (Iic T) T := by
  obtain ⟨s,hs,_,hn⟩ := H.last_size
  exact ⟨s,hn h,hs⟩

theorem FirstLine.inward_end (H : FirstLine M T q v) : M.relative (q T) (v T) < 0 := by
  have ht := right_mem_Icc.mpr H.time.le
  have hn : ¬ Coincide (q T) := by
    intro h
    have hp := (Sundman.lengths (H.ordinary T ht)).1
    rw [h.1,sub_self,norm_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨s,hs,hd⟩ := H.contact.last_negative hn
  have he := (hd.derivWithin (uniqueDiffWithinAt_Iic T)).symm.trans
    ((M.spread_deriv (H.speed T ht)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic T))
  unfold Masses.inward at he
  linarith only [hs,he]

end ThreeBody.Release
