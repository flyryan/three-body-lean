module

public import ThreeBody.SpaceSearchSchedule

/-! # The midpoint comparison stabilizes even at exact equality -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {u : ℝ} {l r : ℚ}

lemma residue_zero {z : Sphere} (hh : 0 < z.2.2) (ht : stamp z = T) :
    timeResidual T z = 0 := by
  rw [← ht,timeResidual,stamp]
  field_simp
  ring

/-- At sufficiently high precision a fixed bracket always takes the
same next step. At a genuine tie, the ambiguity persists and the
algorithm deterministically selects the middle half. -/
lemma Accurate.decision (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T)
    (hl : (l:ℝ) < u) (hr : u < (r:ℝ)) (hq : edgeBound l r < 1) :
    ∃ s : Ordering, (subLeft l r s:ℝ) < u ∧ u < (subRight l r s:ℝ) ∧
      ∀ᶠ n in atTop, direction o (budgetBox l r n) = s := by
  let z : ℚ := (l+r)/2
  have hz : |(z:ℝ)| ≤ edgeBound l r := by
    simpa only [z,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,midArg] using midArg_le l r
  have hv := H.budget_residual D hq hz
  have hm := H.budget_margin hq
  have he := D.positive _ (hz.trans_lt hq)
  have hw (n : ℕ) := (H.onBox (budgetBox l r n)).clock D hq hz
  rcases lt_trichotomy u (z:ℝ) with h | h | h
  · refine ⟨.lt,hl,h,?_⟩
    have hpos := (residual_pos he).mpr
      (ht.symm.trans_lt (D.clock (abs_lt.mp hu) (abs_lt.mp (hz.trans_lt hq)) h))
    filter_upwards [hm.eventually_lt hv hpos] with n hn
    exact direction_lt hn
  · have ht' : stamp (v z) = T := by rw [← h]; exact ht
    refine ⟨.eq,?_,?_,?_⟩
    · simp only [subLeft,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
      simp only [z,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] at h
      linarith
    · simp only [subRight,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
      simp only [z,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] at h
      linarith
    exact Eventually.of_forall fun n => direction_eq (by
      have h₀ := hw n
      rw [residue_zero he ht',zero_sub,abs_neg] at h₀
      exact h₀)
  · refine ⟨.gt,h,hr,?_⟩
    have hneg := (residual_neg he).mpr
      ((D.clock (abs_lt.mp (hz.trans_lt hq)) (abs_lt.mp hu) h).trans_eq ht)
    have hm' := hm.neg
    rw [neg_zero] at hm'
    filter_upwards [hv.eventually_lt hm' hneg] with n hn
    exact direction_gt hn ((abs_nonneg _).trans (hw n))

end Search

end ThreeBody.Space
