module

public import ThreeBody.FlyOpening

/-! # One strictly positive separation bound on the whole escaping end -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def clearance (p : Phase) := min (length p) (min ‖minus p‖ ‖plus p‖)
def excess (p : Phase) := |momentum p| - 2000/height p
def marginSq (p : Phase) := min 1 ((excess p)^2)

lemma clearance_cont : Continuous clearance := by
  unfold clearance length minus plus outer base root
  fun_prop

lemma clearance_pos (hp : p ∈ domain) (hl : 0 < length p) : 0 < clearance p :=
  lt_min hl (lt_min hp.1 hp.2)

lemma clearance_mirror (p : Phase) : clearance (mirror p) = clearance p := by
  rw [clearance,(mirror_sides _).1,(mirror_sides _).2,norm_neg,norm_neg,min_comm ‖plus p‖]
  rfl

lemma margin_pos (hj : secure p) : 0 < marginSq p :=
  lt_min zero_lt_one (sq_pos_of_pos (sub_pos.mpr hj))

lemma margin_cont (ha : Anchor d p) : ContinuousAt marginSq p := by
  have hh : 0 < height p := lt_trans (by norm_num) ha.tall
  have hv : ContinuousAt excess p := momentum_cont.abs.continuousAt.sub
    (continuousAt_const.div height_cont.continuousAt hh.ne')
  exact continuousAt_const.min (hv.pow 2)

theorem Run.protected (H : Run z T) (G : Leaving (z 0)) (hj : secure (z 0))
    (ht : t ∈ Icc 0 T) : marginSq (z 0) ≤ clearance (z t) := by
  have hh : excess (z 0) ≤ |momentum (z t)| := by
    have he := H.momentum_bound G ht
    rw [abs_sub_comm] at he
    unfold excess
    linarith only [he,abs_sub_abs_le_abs_sub (momentum (z 0)) (momentum (z t))]
  have hp : 0 < excess (z 0) := sub_pos.mpr hj
  have hb := pow_le_pow_left₀ hp.le hh 2
  rw [sq_abs] at hb
  have hs := sides (H.far G ht)
  have hw : marginSq (z 0) ≤ height (z t)/2 :=
    (min_le_left _ _).trans (by linarith only [(H.far G ht).1])
  exact le_min ((min_le_right _ _).trans (hb.trans (H.momentum_sq G ht)))
    (le_min (hw.trans hs.1) (hw.trans hs.2))

def sheltered (d r : ℝ) (p : Phase) := ∃ z, z 0 = p ∧ Sails d z ∧
    ∀ t ≥ 0, r ≤ clearance (z t)

theorem safe_tail (hd : 0 < d) (ht : 0 < T) (H : Run z T)
    (ha : ∀ t ∈ Icc 0 T, near d (z t) ∧ r < clearance (z t))
    (hj : guarded d (z T)) (hr : r < marginSq (z T))
    (hf : Constraints (z 0)) : sheltered d r (z 0) := by
  have hg := ((H.constraints (right_mem_Icc.mpr ht.le)).mpr hf).defect_one
  have G := hj.1.leaves hg
  obtain ⟨w,hw,W⟩ := G.extends_forever
  have Gw : Leaving (w 0) := hw.symm ▸ G
  have hs (t : ℝ) (hu : 0 ≤ t) : near d (splice z w T t) ∧ r ≤ clearance (splice z w T t) := by
    rcases le_total t T with h|h
    · rw [before z w h]; exact ⟨(ha _ ⟨hu,h⟩).1,(ha _ ⟨hu,h⟩).2.le⟩
    rw [after hw h]
    have hi := right_mem_Icc.mpr (sub_nonneg.mpr h)
    refine ⟨(W.part _).confined Gw hi hd (by rw [hw]; exact hj.1.distant),?_⟩
    have hh := (W.part _).protected Gw (by rw [hw];exact hj.2) hi
    rw [hw] at hh
    exact hr.le.trans hh
  refine ⟨splice z w T,before _ _ ht.le,⟨?_,fun t h => (hs t h).1,
    T,ht,by rw [before z w le_rfl];exact G⟩,fun t h => (hs t h).2⟩
  intro t h
  exact FlowPiece.link (r := t) H (W.part (t-T)) hw t (right_mem_Icc.mpr h)

end ThreeBody.Release.Escape.Lift
