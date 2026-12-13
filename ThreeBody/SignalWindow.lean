module

public import ThreeBody.LineSignal

/-! # A certified time interval from any regular prefix that raises the warning -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E} {z : ℝ → State E} {δ : ℝ}

lemma Alignment.prefix_lt (H : Alignment M T q v) (G : Piece M t z)
    (he : z 0 = phase q v 0) (ht : 0 < t) : t < T := by
  have h := H.latest (to_stretch G ht) he.symm
  rcases h.eq_or_lt with h|h
  · subst t
    have hg : Arrival M T (fun s => (z s).1) (fun s => (z s).2) :=
      ⟨to_stretch G ht,fun s hs => (G s hs).2.continuousAt.fst.continuousWithinAt⟩
    have ha : q T = (z T).1 := H.agree hg he.symm le_rfl (right_mem_Icc.mpr ht.le)
    exact False.elim ((line_iff _).mp H.line (by rw [ha];exact (G T (right_mem_Icc.mpr ht.le)).1))
  exact h

lemma HitsLine.endpoints (H : HitsLine M Z) :
    ∃ q v, phase q v 0 = Z ∧ Alignment M (untilLine M Z) q v := by
  obtain ⟨T,q,v,rfl,G⟩ := H
  exact ⟨q,v,rfl,G.end_time ▸ G⟩

lemma HitsLine.later (H : HitsLine M Z) (ht : t ∈ durations M Z) : t < untilLine M Z := by
  obtain ⟨q,v,he,G⟩ := H.endpoints
  obtain ⟨ht,z,hz,K⟩ := ht
  exact G.prefix_lt K (hz.trans he.symm) ht

theorem Alignment.short (H : Alignment M T q v) (hn : NoSpin M (q 0) (v 0))
    (G : Piece M t z) (he : z 0 = phase q v 0) (ht : 0 < t) (hd : 0 < δ)
    (ha : Urgent M δ (z t)) : t < T ∧ T < t+δ := by
  have h := H.prefix_lt G he ht
  have hh := piece_same G (to_piece H.toStretch h) he (right_mem_Icc.mpr ht.le) le_rfl
  exact ⟨h,short_end (H.segment hn) ⟨ht.le,h⟩ hd (hh ▸ ha)⟩

theorem signal_window [CompleteSpace E] (hn : NoSpin M Z.1 Z.2)
    (G : Piece M t z) (he : z 0 = Z) (ht : 0 < t) (hd : 0 < δ)
    (ha : Urgent M δ (z t)) :
    HitsLine M Z ∧ t < untilLine M Z ∧ untilLine M Z < t+δ := by
  have hq : triangle Z.1 := by rw [← he];exact (G 0 (left_mem_Icc.mpr ht.le)).1
  have H := (alignment_iff_signal hq hn hd).mpr ⟨t,ht,z,he,G,ha⟩
  obtain ⟨q,v,h,G'⟩ := H.endpoints
  refine ⟨H,G'.short ?_ G (he.trans h.symm) ht hd ha⟩
  rw [← h] at hn
  exact hn

end ThreeBody.Release
