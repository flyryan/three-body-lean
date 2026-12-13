module

public import ThreeBody.GlobalEscape
public import ThreeBody.ReleaseWarning

/-! # An exact finite witness and arbitrarily short observation windows for every first alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Axis
variable {Z : State E} {δ : ℝ} {z : ℝ → State E}

theorem infinite_positive (G : ∀ T : ℝ, 0 < T → Stretch M T q v)
    (hn : NoSpin M (q 0) (v 0)) (ht : 0 ≤ t) :
    0 < A M (q t) (v t) ∧ 0 < C M (q t) (v t) := by
  have main (f : ℝ → ℝ) (H : ∀ T, 0 < T → Expires f T) : 0 < f t := by
    by_contra! h
    let u := t+1
    have hu : t < u := lt_add_one _
    have h₀ := ht.trans_lt hu
    have hi := lt_add_one u
    have ha : f u < 0 := ((H (u+1) (h₀.trans hi)).decreases ⟨ht,hu.trans hi⟩
      ⟨h₀.le,hi⟩ hu).trans_le h
    have hb := lt_sub_iff_add_lt.mpr (show u+(f u)⁻¹ < u from add_lt_of_neg_right _ (inv_lt_zero.mpr ha))
    exact (lt_irrefl _) ((H _ (h₀.trans hb)).deadline ⟨h₀.le,hb⟩ ha)
  exact ⟨main _ (fun _ h => (two_clocks ((G _ h).segment hn)).1),
    main _ (fun _ h => (two_clocks ((G _ h).segment hn)).2)⟩

theorem Forever.positive (G : Forever M Z) (hn : NoSpin M Z.1 Z.2)
    (H : Piece M t z) (he : z 0 = Z) (ht : 0 ≤ t) :
    0 < A M (z t).1 (z t).2 ∧ 0 < C M (z t).1 (z t).2 := by
  obtain ⟨q,v,rfl,F⟩ := G
  have hu := lt_add_one t
  rw [piece_same H (to_piece (F _ (ht.trans_lt hu)) hu) he (right_mem_Icc.mpr ht) le_rfl]
  exact infinite_positive F hn ht

theorem HitsLine.signal (H : HitsLine M Z) (hn : NoSpin M Z.1 Z.2) (δ : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∃ z, z 0 = Z ∧ Piece M t z ∧ Urgent M δ (z t) := by
  obtain ⟨T,q,v,rfl,H⟩ := H
  obtain ⟨t,ht,hu⟩ := warning (H.segment hn) H.time H.continuous H.line δ⁻¹
  exact ⟨t,ht.1,phase q v,rfl,to_piece H.toStretch ht.2,hu⟩

variable [CompleteSpace E]

theorem alignment_if_nonpositive (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2)
    (h : A M Z.1 Z.2 ≤ 0 ∨ C M Z.1 Z.2 ≤ 0) : HitsLine M Z := by
  rcases dichotomy hq hn with h|⟨⟨q,v,rfl,H⟩,_⟩
  · exact h.1
  have hh := infinite_positive H hn le_rfl
  exact False.elim (h.elim hh.1.not_ge hh.2.not_ge)

theorem alignment_iff_signal (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2) (hd : 0 < δ) :
    HitsLine M Z ↔ ∃ t : ℝ, 0 < t ∧ ∃ z, z 0 = Z ∧ Piece M t z ∧ Urgent M δ (z t) := by
  refine ⟨fun H => H.signal hn δ,?_⟩
  rintro ⟨u,hu,z,he,H,ha⟩
  rcases dichotomy hq hn with h|⟨G,_⟩
  · exact h.1
  obtain ⟨h₁,h₂⟩ := G.positive hn H he hu.le
  have hb := neg_neg_of_pos (inv_pos.mpr hd)
  exact False.elim (ha.elim (fun h => h₁.not_ge (h.trans hb).le) (fun h => h₂.not_ge (h.trans hb).le))

end ThreeBody.Release
