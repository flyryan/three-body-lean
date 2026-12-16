module

public import ThreeBody.SpaceRaritySlice

/-! # Testing boxes on the implicit curve -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice
open Set
variable {A T D : Band} {k t : ℝ}

/-- The two tested faces straddle the unique implicit mean. -/
def straddle (A T D : Band) : Bool :=
  decide (0 ≤ A.lo ∧ A.lo ≤ A.hi ∧ 32*A.hi ≤ Band.unit ∧ 0<(bden T D).lo) &&
  (offset A T D).above && (field (pinned A.lo) T D).below && (field (pinned A.hi) T D).above

lemma span (ha : A.lo ≤ A.hi) :
    A.contains (value A.lo) ∧ A.contains (value A.hi) := by
  rw [limits,limits]
  have hv := monotone.monotone ha
  exact ⟨left_mem_Icc.mpr hv,right_mem_Icc.mpr hv⟩

lemma faces (h : straddle A T D=true) (hz : Zone k t)
    (ht : T.contains t) (hd : D.contains (k*t)) :
    A.contains (axis k t) ∧ 0<(bden T D).lo := by
  simp only [straddle,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₀,h₁,h₂,he⟩,hp⟩,hl⟩,hr⟩ := h
  have ha : ∀ a, A.contains a → Positive k t a := fun _ hu =>
    ⟨within hu h₀ h₂,lower (offset_ok hu ht hd he) hp⟩
  have hx := span h₁
  have hy := upper (field_ok (pin A.lo) ht hd he) hl
  have hw := lower (field_ok (pin A.hi) ht hd he) hr
  rw [limits]
  have eq := hz.root.eq
  exact ⟨⟨(hz.ordered (ha _ hx.1) hz.root.toPositive (hy.trans_eq eq.symm)).le,
    (hz.ordered hz.root.toPositive (ha _ hx.2) (eq.trans_lt hw)).le⟩,he⟩

def rockBox (A T D : Band) := Narrow.bP8 A (bshare A T D) T D

lemma rock_ok (h : straddle A T D=true) (hz : Zone k t)
    (ht : T.contains t) (hd : D.contains (k*t)) :
    (rockBox A T D).contains (moving k t rock).val := by
  obtain ⟨ha,he⟩ := faces h hz ht hd
  rw [rock_eq]
  exact Narrow.nearP8 ha (share_ok ha ht hd he) ht hd

lemma location_ok (h : straddle A T D=true) (hz : Zone k t)
    (ht : T.contains t) (hd : D.contains (k*t)) :
    (offset A T D).contains (location k t) := by
  obtain ⟨ha,he⟩ := faces h hz ht hd
  exact offset_ok ha ht hd he

end Arc.Slice

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
