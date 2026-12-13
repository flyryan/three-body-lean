module

public import ThreeBody.BrakeStart
public import ThreeBody.RadialDecision

/-! # Only the equilateral release reaches a triple collision at first contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

def Coincide (Q : Bodies E) := Q.1 = Q.2.1 ∧ Q.2.1 = Q.2.2

omit [InnerProductSpace ℝ E] in
lemma distances_zero : distances Q = 0 ↔ Coincide Q := by
  simp only [distances,Prod.mk_eq_zero, leftGap,rightGap,norm_eq_zero,sub_eq_zero,Coincide]
  constructor
  · exact fun h => ⟨h.1.symm,h.2.1.symm⟩
  exact fun h => ⟨h.1.symm,h.2.symm,(h.1.trans h.2).symm⟩

lemma coincident_line (h : Coincide Q) : lineup Q := by
  refine ⟨0,0,0,?_,?_⟩
  · simp [leftGap,h.1]
  simp [rightGap,h.2]

theorem Contact.triple (H : Contact M T q v) (h : Coincide (q T)) :
    Collapse M (q 0) (M.center (0:Bodies E)) T 0 := by
  refine ⟨rfl,q,v,⟨H.time,H.continuous,?_,H.rank,h,
    fun _ ht => H.speed _ (Ioo_subset_Ico_self ht),
    fun _ ht => H.newton _ (Ioo_subset_Ico_self ht)⟩,rfl,H.rest⟩
  exact (H.newton _ (left_mem_Ico.mpr H.time)).continuousAt.continuousWithinAt

theorem first_of_total (hh : Collapse M Q (M.center (0:Bodies E)) T 0) :
    ∃ p w, p 0 = Q ∧ FirstContact M T p w ∧ Coincide (p T) := by
  obtain ⟨_,q,v,H,he,h₀⟩ := hh
  obtain ⟨p,w,G,hp,_⟩ := from_right H.time h₀ H.positions H.velocities H.rank H.speed H.newton
  have ht : Coincide (p T) := by rw [hp H.time.le];exact H.finish
  exact ⟨p,w,(hp self_mem_Ici).trans he,⟨G,coincident_line ht⟩,ht⟩

theorem FirstContact.total_iff [ProperSpace E] (H : FirstContact M T q v) :
    Coincide (q T) ↔ equilateral (q 0) := by
  have h := Sundman.rest_decision M (H.rank 0 (left_mem_Ico.mpr H.time)) (V := 0)
    (by simp [leftGap]) (by simp [rightGap])
  refine ⟨fun hh => h.mp ⟨T,H.triple hh⟩,?_⟩
  intro he
  obtain ⟨S,hs⟩ := h.mpr he
  obtain ⟨p,w,hp,G,hg⟩ := first_of_total hs
  obtain ⟨rfl,hq,_⟩ := H.unique G hp.symm
  rw [show q T = p T from hq (right_mem_Icc.mpr H.time.le)]
  exact hg

theorem firstMap_origin [ProperSpace E] {h : ℝ} (X : Domain E M h) :
    firstMap X = 0 ↔ X.val.1 = X.val.2.1 ∧ X.val.2.1 = X.val.2.2 := by
  obtain ⟨T,q,v,H,_,hx,he⟩ := firstMap_spec X
  rw [← he,distances_zero,H.total_iff,← hx]
  unfold equilateral d12 d13 d23 distances leftGap rightGap
  simp only
  rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

end ThreeBody.Release
