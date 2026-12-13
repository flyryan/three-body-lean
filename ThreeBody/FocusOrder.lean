module

public import ThreeBody.RayCompare

/-! # Strict preservation of the order of the middle fractions at a transverse focus -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

lemma right_order (H : Focus M h T P) (G : Focus M h S Q)
    (hd : Separate P Q T S) (ha : 0 < W M (P.x 0)) (hx : P.x 0 < Q.x 0) :
    P.x T < Q.x S := by
  by_contra! he
  obtain ⟨D⟩ := match_exists H G hd ha hx he
  exact D.impossible

/-- This is the comparison of two scalar systems. The hypotheses include
a common energy, nonintersection up to both ends, the two differential
equations for the shape and a pole at each end. -/
theorem focus_order (H : Focus M h T P) (G : Focus M h S Q)
    (hd : Separate P Q T S) (hx : P.x 0 < Q.x 0) : P.x T < Q.x S := by
  rcases lt_or_ge 0 (W M (P.x 0)) with ha|ha
  · exact right_order H G hd ha hx
  rcases lt_or_ge (W M (Q.x 0)) 0 with hb|hb
  · have hw : 0 < W (swap M) ((mirror Q).x 0) := by
      rw [mirror,W_swap]
      exact neg_pos.mpr hb
    exact (sub_lt_sub_iff_left 1).mp
      (right_order G.mirror H.mirror hd.flip hw (sub_lt_sub_left hx 1))
  exact (H.leftward ha H.finish).trans_lt (hx.trans_le (G.rightward hb G.finish))

lemma Separate.symm (H : Separate P Q T S) : Separate Q P S T :=
  fun t ht u hu he => Ne.symm (H u hu t ht he.symm)

theorem unique_fraction (H : Focus M h T P) (G : Focus M h S Q)
    (hd : P.x 0 ≠ Q.x 0 → Separate P Q T S) (he : P.x T = Q.x S) : P.x 0 = Q.x 0 := by
  rcases lt_trichotomy (P.x 0) (Q.x 0) with hl|hl|hl
  · exact ((focus_order H G (hd hl.ne) hl).ne he).elim
  · exact hl
  exact ((focus_order G H (hd hl.ne').symm hl).ne he.symm).elim

end ThreeBody.Release.Cut
