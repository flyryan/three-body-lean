module

public import ThreeBody.ReadingInverse

/-! # Two missing readings or one unknown error among fourteen measurements -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Recovery

def AllSelections (F : State → Report) (r L : ℝ) : Prop :=
  ∀ J : Selection, J.card = 12 → Nonempty (Certificate F J r L)

theorem selections : (Finset.univ.powersetCard 12 : Finset Selection).card = 91 := by
  rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  decide +kernel

/-- The finite set s marks readings that need not agree. -/
def agrees (x y : Report) (s : Selection) (ε : ℝ) :=
  ∀ i, i ∉ s → |x i - y i| ≤ ε

def compatible (x y : Report) (k : ℕ) (ε : ℝ) :=
  ∃ s : Selection, s.card ≤ k ∧ agrees x y s ε

variable {F : State → Report} {s t : Selection} {r L ε : ℝ} {x z : State} {Y : Report}

theorem common (hs : s.card ≤ 2) : ∃ J : Selection, J.card = 12 ∧ ∀ i ∈ J, i ∉ s := by
  have h : 12 ≤ (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨J,hJ,hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨J,hc,fun _ hi => (Finset.mem_sdiff.mp (hJ hi)).2⟩

namespace AllSelections
variable (H : AllSelections F r L)
include H

/-- Up to two indices may be absent from the common observations. -/
theorem stable (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hx : x ∈ domain r) (hz : z ∈ domain r) (h : (s ∪ t).card ≤ 2)
    (ha : agrees (F x) Y s ε) (hb : agrees (F z) Y t ε) :
    ‖x-z‖ ≤ 2 * L * ε := by
  obtain ⟨J,hJ,hw⟩ := common h
  obtain ⟨C⟩ := H J hJ
  have ht : ‖restrict J (F x) - restrict J (F z)‖ ≤ 2*ε := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi := hw i i.2
    change ‖F x i-F z i‖ ≤ _
    rw [Real.norm_eq_abs]
    have h₁ := ha i (fun hh => hi (Finset.mem_union.mpr (Or.inl hh)))
    have h₂ := hb i (fun hh => hi (Finset.mem_union.mpr (Or.inr hh)))
    rw [abs_sub_comm] at h₂
    linarith only [abs_sub_le (F x i) (Y i) (F z i),h₁,h₂]
  have hc := (C.inverse hx hz).trans (mul_le_mul_of_nonneg_left ht hL)
  linarith only [hc]

theorem two_missing (hL : 0 ≤ L) (he : 0 ≤ ε) (hx : x ∈ domain r) (hz : z ∈ domain r)
    (hs : s.card ≤ 2) (ha : agrees (F x) Y s ε) (hb : agrees (F z) Y s ε) :
    ‖x-z‖ ≤ 2 * L * ε :=
  H.stable hL he hx hz (by simpa using hs) ha hb

/-- The unknown bad index may differ for the two candidate states. -/
theorem one_bad (hL : 0 ≤ L) (he : 0 ≤ ε) (hx : x ∈ domain r) (hz : z ∈ domain r)
    (ha : compatible (F x) Y 1 ε) (hb : compatible (F z) Y 1 ε) :
    ‖x-z‖ ≤ 2 * L * ε := by
  obtain ⟨s,hs,ha⟩ := ha
  obtain ⟨t,ht,hb⟩ := hb
  apply H.stable hL he hx hz _ ha hb
  exact (Finset.card_union_le s t).trans (Nat.add_le_add hs ht)

theorem exact_one_bad (hL : 0 ≤ L) (hx : x ∈ domain r) (hz : z ∈ domain r)
    (ha : compatible (F x) Y 1 0) (hb : compatible (F z) Y 1 0) : x = z := by
  simpa [sub_eq_zero] using H.one_bad hL le_rfl hx hz ha hb

end AllSelections

/-- The numerical hypotheses for the small box are explicit premises.
No matrix estimates for a Newtonian event map are taken as axioms. -/
theorem small_box (H : AllSelections F (1/2^25) 71000) (he : 0 ≤ ε)
    (hx : x ∈ domain (1/2^25)) (hz : z ∈ domain (1/2^25))
    (ha : compatible (F x) Y 1 ε) (hb : compatible (F z) Y 1 ε) :
    ‖x-z‖ ≤ 142000 * ε := by
  have h := H.one_bad (by norm_num) he hx hz ha hb
  norm_num at h
  exact h

/-- Conversely, two distinct states agreeing outside three slots would
permit a shared report with at most two corruptions in each explanation.
The existence of such a pair for a particular physical map is separate. -/
theorem ambiguous (hs : s.card = 3) (h : agrees (F x) (F z) s 0) :
    ∃ Y, compatible (F x) Y 2 0 ∧ compatible (F z) Y 2 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let Y : Report := fun j => if j = i then F z j else F x j
  refine ⟨Y,⟨{i},by simp,?_⟩,⟨s.erase i,?_,?_⟩⟩
  · intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [Y,hj]
  · rw [Finset.card_erase_of_mem hi,hs]
  intro j hj
  by_cases hji : j = i
  · simp [Y,hji]
  have hw : j ∉ s := fun ht => hj (Finset.mem_erase.mpr ⟨hji,ht⟩)
  simpa only [Y,ite_eq_right hji,abs_sub_comm (F z j)] using h j hw

end Recovery

end ThreeBody
