module

public import ThreeBody.SpatialSplitSearchScan

/-! # Proof of the search invariant and a logarithmic query bound -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

variable {F : ℕ → Bool} {lo hi fuel pivot : ℕ} {a : Run}

lemma missed (h : Desc F lo hi) (hl : lo ≤ pivot) (hu : pivot < hi)
    (he : ¬ F pivot=true) (j : Spec F lo pivot fuel a) :
    Spec F lo hi (fuel+1) ⟨a.stop,pivot::a.trace⟩ := by
  have hp := j.upper
  constructor
  · exact j.lower
  · exact hp.trans hu.le
  · intro i hn hn'
    by_cases hi' : i < pivot
    · exact j.answer i hn hi'
    exact iff_of_false (fun hh => he (h pivot i hl (le_of_not_gt hi') hn' hh))
      (show ¬i<a.stop by omega)
  · exact Nat.succ_le_succ j.budget
  · intro i hmem
    rcases List.mem_cons.mp hmem with rfl|hmem
    · exact ⟨hl,hu⟩
    have hm := j.inside i hmem
    omega
  exact List.nodup_cons.mpr ⟨fun ha => (Nat.lt_irrefl _) (j.inside _ ha).2,j.once⟩

theorem scan_ok (h : Desc F lo hi) (hl : lo≤hi) (hs : hi-lo<2^fuel) :
    Spec F lo hi fuel (scan F fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hs
    have := show hi=lo by omega
    subst hi
    exact done F lo 0
  | succ fuel ih =>
    rw [pow_succ] at hs
    rw [scan]
    by_cases he : lo<hi
    · simp only [ite_eq_left he]
      let m := (lo+hi)/2
      have h₁ : lo≤m := by unfold m; omega
      have h₂ : m<hi := by unfold m; omega
      split
      next hh =>
        apply found h h₁ h₂ hh
        apply ih _ h₂ (by unfold m;omega)
        intro i j ha hb hc
        exact h i j (by omega) hb hc
      next hh =>
        apply missed h h₁ h₂ hh
        apply ih _ h₁ (by unfold m;omega)
        intro i j ha hb hc
        exact h i j ha hb (by omega)
    rw [ite_eq_right he]
    have := show hi=lo by omega
    subst hi
    exact done F lo (fuel+1)

lemma half_bound (n : ℕ) : n/2<2^n.log2 := by
  have h : n<2^(n.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at h
  omega

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
