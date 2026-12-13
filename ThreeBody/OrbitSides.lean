module

public import ThreeBody.OrbitCrossing

/-! # One sign on each side of the unique collision angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

variable [CompleteSpace E]

lemma switch_interval (A : Axes E) (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ c, |c| < 1 →
      (c < binaryAngle A M e → reading A M e c < 0) ∧
      (binaryAngle A M e < c → 0 < reading A M e c) := by
  filter_upwards [angle_spec A M,uniform_sides E M one_pos,
    brackets (switch M-1) (switch M+1),self_mem_nhdsWithin,
    uniform_localization E M one_pos] with e hb hs hh h₀ hl c hc
  have he : 0 < e := h₀
  let α := binaryAngle A M e
  let l := e*(switch M-1)
  let r := e*(switch M+1)
  have hp := placed A M he hb.1
  have hα := hl _ hp.1 hp.2.1 hb.2.1
  rw [tilt,hp.2.2.1,hp.2.1,abs_lt] at hα
  have h₁ : l < α := by
    rw [show l = (switch M-1)*e by unfold l; ring,← lt_div_iff₀ he]
    exact show switch M-1 < binaryAngle A M e / e by linarith
  have h₂ : α < r := by
    rw [show r = (switch M+1)*e by unfold r; ring,← div_lt_iff₀ he]
    exact show binaryAngle A M e / e < switch M+1 by linarith
  have hlower (u) (hu : |u| < 1) (hle : u ≤ l) : reading A M e u < 0 := by
    have hx := placed A M he hu
    have hm := (hs _ hx.1 hx.2.1).2 (by
      rw [tilt,hx.2.2.1,hx.2.1,div_le_iff₀ he,mul_comm (switch M-1)]; exact hle)
    rw [reading,difference,hm.2.2 (by norm_num)]
    exact sub_neg.mpr (lt_add_of_pos_right _ hm.1.2.1)
  have hupper (u) (hu : |u| < 1) (hle : r ≤ u) : 0 < reading A M e u := by
    have hx := placed A M he hu
    have hm := (hs _ hx.1 hx.2.1).1 (by
      rw [tilt,hx.2.2.1,hx.2.1,le_div_iff₀ he,mul_comm (switch M+1)]; exact hle)
    rw [reading,difference,hm.2.1 one_pos]
    exact sub_pos.mpr (lt_add_of_pos_left _ hm.1.2.1)
  have hab : switch M-1 ≤ switch M+1 := by linarith
  have hL : |l| < 1 := hh _ (left_mem_Icc.mpr hab)
  have hR : |r| < 1 := hh _ (right_mem_Icc.mpr hab)
  have hbnd (u) (hu : u ∈ Icc l r) : |u| < 1 :=
    abs_lt.mpr ⟨(abs_lt.mp hL).1.trans_le hu.1,hu.2.trans_lt (abs_lt.mp hR).2⟩
  have hcont : ContinuousOn (reading A M e) (Icc l r) := by
    intro t ht
    exact ((reading_cont A M he (hbnd _ ht)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  constructor
  · intro h
    rcases le_total c l with h'|h'
    · exact hlower _ hc h'
    by_contra! hn
    have hi : Icc l c ⊆ Icc l r := Icc_subset_Icc_right (h.trans h₂).le
    obtain ⟨u,hu,heq⟩ := intermediate_value_Icc h' (hcont.mono hi)
      (show (0:ℝ) ∈ _ from ⟨(hlower _ hL le_rfl).le,hn⟩)
    exact (hu.2.trans_lt h).ne ((hb.2.2 u (hbnd u (hi hu))).mp heq)
  intro h
  rcases le_total r c with h'|h'
  · exact hupper _ hc h'
  by_contra! hn
  have hi : Icc c r ⊆ Icc l r := Icc_subset_Icc_left (h₁.trans h).le
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc h' (hcont.mono hi)
    (show (0:ℝ) ∈ _ from ⟨hn,(hupper _ hR le_rfl).le⟩)
  exact (h.trans_le hu.1).ne' ((hb.2.2 u (hbnd u (hi hu))).mp heq)

end Far

end ThreeBody.Release
