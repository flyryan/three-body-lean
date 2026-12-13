module

public import ThreeBody.BrakeWait

/-! # The terminal size and shape order the release energies strictly by duration -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

namespace Arc
variable (H : Arc D T P) (G : Arc D S Q)
include H G

theorem energy_lt [Nonempty ι] (hp : Rest P) (hq : Rest Q)
    (hm : Match P T Q S) (ht : S < T) : Q.h D 0 < P.h D 0 := by
  by_contra! h
  rw [hq.binding] at h
  let r := T-S
  have hr : r ∈ Ioo 0 T := ⟨sub_pos.mpr ht,sub_lt_self _ G.time⟩
  have he : r+S = T := sub_add_cancel T S
  have hL := H.cut hr.1.le G.time he
  have hM : Match (later P r) S Q S := by
    intro R
    unfold later
    dsimp only
    rw [he]
    exact hm R
  have hw := H.wait_positive hp (G.regular G.start) h hr
  have hc := hL.common_end G hM G.start
  rw [symmetric,difference,difference,hq.radial,hq.zero,sub_zero,add_zero] at hc
  have hl : (later P r).radial 0 = P.radial r := by simp [Path.radial,later]
  have ht' : (later P r).tensor 0 = P.tensor r := by
    simp [Path.tensor,Path.left,Path.right,Path.detGram,later]
  rw [hl,ht'] at hc
  exact hw.not_ge hc

theorem time_eq [Nonempty ι] (hp : Rest P) (hq : Rest Q) (hm : Match P T Q S)
    (he : P.h D 0 = Q.h D 0) : T = S := by
  rcases lt_trichotomy S T with h|h|h
  · exact ((H.energy_lt G hp hq hm h).ne he.symm).elim
  · exact h.symm
  exact ((G.energy_lt H hq hp hm.symm h).ne he).elim
end Arc

namespace Arc
variable (H : Arc D T P) (G : Arc D T Q)
include H G

lemma rest_locked (hp : Rest P) (hq : Rest Q) (hm : Match P T Q T) (ht : t ∈ Ioo 0 T) :
    Locked D P Q t := by
  apply H.rigid G hm _ ht
  rw [symmetric,difference,difference,hp.radial,hq.radial,hp.zero,hq.zero]
  norm_num

theorem lengths (hp : Rest P) (hq : Rest Q) (hm : Match P T Q T)
    (ht : t ∈ Icc 0 T) (i : ι) : D.sep (Q.x t) (Q.y t) i = D.sep (P.x t) (P.y t) i := by
  have he : EqOn (fun u => D.sep (Q.x u) (Q.y u) i)
      (fun u => D.sep (P.x u) (P.y u) i) (Ioo 0 T) :=
    fun _ hu => (H.rest_locked G hp hq hm hu).lengths i
  have ha : ContinuousOn (fun u => D.sep (P.x u) (P.y u) i) (Icc 0 T) :=
    (H.xc.add (H.yc.const_smul _)).norm
  have hb : ContinuousOn (fun u => D.sep (Q.x u) (Q.y u) i) (Icc 0 T) :=
    (G.xc.add (G.yc.const_smul _)).norm
  rw [← closure_Ioo H.time.ne] at ha hb ht
  exact he.of_subset_closure hb ha subset_closure (Subset.refl _) ht

theorem energy_eq (hp : Rest P) (hq : Rest Q) (hm : Match P T Q T) : P.h D 0 = Q.h D 0 := by
  rw [hp.binding,hq.binding]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (D.c i / ·) (H.lengths G hp hq hm (left_mem_Icc.mpr H.time.le) i).symm

end Arc

theorem history [Nonempty ι] (H : Arc D T P) (G : Arc D S Q)
    (hp : Rest P) (hq : Rest Q) (hm : Match P T Q S) (he : P.h D 0 = Q.h D 0) :
    T = S ∧ ∀ t ∈ Icc 0 T, ∀ i, D.sep (Q.x t) (Q.y t) i = D.sep (P.x t) (P.y t) i := by
  have ht := H.time_eq G hp hq hm he
  subst S
  exact ⟨rfl,fun _ hu => H.lengths G hp hq hm hu⟩

end ThreeBody.Brake
