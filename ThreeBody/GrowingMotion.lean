module

public import ThreeBody.GrowingVelocity

/-! # Every pair moves apart all the way to a specified first lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Growing
open Scalene (Plane xy)
variable {p w : ℝ → Bodies Plane}

lemma side_increases {a b u v : ℝ → Plane} {x y m n : Plane}
    (ht : T ≤ 1) (ca : ContinuousOn a (Icc 0 T)) (cb : ContinuousOn b (Icc 0 T))
    (da : ∀ s ∈ Ioo 0 T, HasDerivAt a (u s) s) (db : ∀ s ∈ Ioo 0 T, HasDerivAt b (v s) s)
    (hx : ‖x-y‖^2 ≤ 51^2) (hv : ‖m-n‖^2 ≤ 102^2) (hd : 416 ≤ ⟪x-y,m-n⟫)
    (h : ∀ s ∈ Ioo 0 T, ‖a s-(x+s • m)‖ < 1/200 ∧ ‖b s-(y+s • n)‖ < 1/200 ∧
      ‖u s-m‖ ≤ 1/100 ∧ ‖v s-n‖ ≤ 1/100) :
    StrictMonoOn (fun s => ‖a s-b s‖^2) (Icc 0 T) := by
  apply increasing (f := fun s => a s-b s) (w := fun s => u s-v s) ht (ca.sub cb)
    (fun s hs => (da s hs).sub (db s hs)) (le_of_sq_le_sq hx (by norm_num))
    (le_of_sq_le_sq hv (by norm_num)) hd
  intro s hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h s hs
  rw [show a s-b s-(x-y+s • (m-n)) = a s-(x+s • m)-(b s-(y+s • n)) by module,
    show u s-v s-(m-n) = u s-m-(v s-n) by abel]
  exact ⟨(norm_sub_le _ _).trans (by linarith only [h₁,h₂]),
    (norm_sub_le _ _).trans (by linarith only [h₃,h₄])⟩

def Expands (p : ℝ → Bodies Plane) (T : ℝ) :=
  StrictMonoOn (fun t => d12 (p t)) (Icc 0 T) ∧
  StrictMonoOn (fun t => d23 (p t)) (Icc 0 T) ∧
  StrictMonoOn (fun t => d13 (p t)) (Icc 0 T)

theorem expands (H : Alignment system T p w)
    (hp : p 0 = startQ) (hw : w 0 = startV) (ht : T < 1) : Expands p T := by
  have h₁ (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt (fun s => (p s).1) (w t).1 t :=
    (H.speed t (Ioo_subset_Ico_self h)).fst
  have h₂ (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt (fun s => (p s).2.1) (w t).2.1 t :=
    (H.speed t (Ioo_subset_Ico_self h)).snd.fst
  have h₃ (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt (fun s => (p s).2.2) (w t).2.2 t :=
    (H.speed t (Ioo_subset_Ico_self h)).snd.snd
  have ha (t : ℝ) (h : t ∈ Ioo 0 T) := close H hp hw ht t (Ioo_subset_Icc_self h)
  have hv (t : ℝ) (h : t ∈ Ioo 0 T) := velocity H hp hw ht (Ioo_subset_Ico_self h)
  simp only [Prod.norm_def,max_lt_iff,max_le_iff,Prod.fst_sub,Prod.snd_sub,
    track,coast,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at ha hv
  have ca := H.continuous.fst
  have cb := H.continuous.snd.fst
  have cc := H.continuous.snd.snd
  refine ⟨side_increases ht.le cb ca h₂ h₁ ?_ ?_ ?_
      (fun s hs => ⟨(ha s hs).2.1,(ha s hs).1,(hv s hs).2.1,(hv s hs).1⟩),
    side_increases ht.le cc cb h₃ h₂ ?_ ?_ ?_
      (fun s hs => ⟨(ha s hs).2.2,(ha s hs).2.1,(hv s hs).2.2,(hv s hs).2.1⟩),
    side_increases ht.le cc ca h₃ h₁ ?_ ?_ ?_
      (fun s hs => ⟨(ha s hs).2.2,(ha s hs).1,(hv s hs).2.2,(hv s hs).1⟩)⟩ <;>
    simp only [startQ,startV,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
      Real.inner_apply,Fin.sum_univ_succ] <;> norm_num

theorem example_from_data :
    ∃ (T : ℝ) (p w : ℝ → Bodies Plane),
      p 0 = startQ ∧ w 0 = startV ∧ Alignment system T p w ∧ Expands p T ∧
      1199/1200 < T ∧ T < 1 ∧ Sundman.ordinary (p T) ∧ Between (p T) := by
  obtain ⟨H,ht⟩ := before_one one_pos
  obtain ⟨p,w,he,G⟩ := H.endpoints
  have hp : p 0 = startQ := congrArg Prod.fst he
  have hw : w 0 = startV := congrArg Prod.snd he
  have h := close G hp hw ht _ (right_mem_Icc.mpr G.time.le)
  obtain ⟨hm,hl⟩ := order_time G.time h G.line
  obtain ⟨h₁,h₂,h₃⟩ := clear G.time.le h
  refine ⟨_,p,w,hp,hw,G,expands G hp hw ht,hl,ht,?_,hm⟩
  rw [Sundman.ordinary,Gaps.regular,gap_sum,leftGap,rightGap]
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

end Growing

end ThreeBody.Release
