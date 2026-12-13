module

public import ThreeBody.JacobiRiccati

/-! # A clock for a rate that decreases faster than minus its square -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

def Expires (a : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn a (Ico 0 T) ∧
    ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt a d t ∧ d < -(a t)^2

namespace Expires
variable {a : ℝ → ℝ} {r s t T : ℝ} (H : Expires a T)
include H

theorem decreases : StrictAntiOn a (Ico 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) H.1
  rw [interior_Ico]
  intro u hu
  obtain ⟨d,hd,he⟩ := H.2 u hu
  rw [hd.deriv]
  exact he.trans_le (neg_nonpos.mpr (sq_nonneg _))

theorem clock_decreases (hs : s ∈ Ico 0 T) (ha : a s < 0) :
    StrictAntiOn (fun u => u-(a u)⁻¹) (Ico s T) := by
  have sub : Ico s T ⊆ Ico 0 T := Ico_subset_Ico_left hs.1
  have hn (u : ℝ) (hu : u ∈ Ico s T) : a u < 0 :=
    (H.decreases.antitoneOn hs (sub hu) hu.1).trans_lt ha
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (continuousOn_id.sub ((H.1.mono sub).inv₀ (fun u hu => (hn u hu).ne)))
  rw [interior_Ico]
  intro u hu
  obtain ⟨d,hd,he⟩ := H.2 u ⟨hs.1.trans_lt hu.1,hu.2⟩
  have hw := (hn u (Ioo_subset_Ico_self hu)).ne
  have hh : HasDerivAt (fun w => w-(a w)⁻¹) (1-(-d/(a u)^2)) u :=
    (hasDerivAt_id' u).sub (hd.inv hw)
  change deriv (fun w => w-(a w)⁻¹) u < 0
  rw [hh.deriv,sub_neg,lt_div_iff₀ (sq_pos_of_ne_zero hw)]
  linarith only [he]

theorem weak_deadline (hs : s ∈ Ico 0 T) (ha : a s < 0) : T ≤ s-(a s)⁻¹ := by
  apply le_of_forall_lt
  intro t ht
  rcases le_or_gt t s with h|h
  · exact h.trans_lt (by linarith only [inv_lt_zero.mpr ha])
  have hh := (H.decreases hs ⟨hs.1.trans h.le,ht⟩ h).trans ha
  exact (show t < t-(a t)⁻¹ by linarith only [inv_lt_zero.mpr hh]).trans
    (H.clock_decreases hs ha (left_mem_Ico.mpr hs.2) ⟨h.le,ht⟩ h)

theorem deadline (hs : s ∈ Ico 0 T) (ha : a s < 0) : T < s-(a s)⁻¹ := by
  obtain ⟨t,h,h'⟩ := exists_between hs.2
  have ht : t ∈ Ico 0 T := ⟨hs.1.trans h.le,h'⟩
  exact (H.weak_deadline ht ((H.decreases hs ht h).trans ha)).trans_lt
    (H.clock_decreases hs ha (left_mem_Ico.mpr hs.2) ⟨h.le,h'⟩ h)

end Expires
end ThreeBody.Release
