module

public import ThreeBody.TiltReverse

/-! # Reading off the middle body from the signed angle -/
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

def SmallPair (Q : Bodies E) := ‖x Q‖ < left Q ∧ ‖x Q‖ < right Q

/-- A positive direction puts body three in the middle. A negative
direction puts body two in the middle. -/
def InOrder (Q : Bodies E) (c : ℝ) :=
  Sundman.ordinary Q ∧ (0 < c → left Q = ‖x Q‖ + right Q) ∧
    (c < 0 → right Q = left Q + ‖x Q‖)

lemma line_order (M : Masses) (hl : lineup Q) (hs : SmallPair Q) (ho : Sundman.ordinary Q)
    (hc : c * cosine M Q = |c|) : InOrder Q c := by
  have hx : 0 < ‖x Q‖ := ho.2.1
  have ha : 0 < left Q := hx.trans hs.1
  have hb : 0 < right Q := hx.trans hs.2
  have hd := Axis.projection M Q
  change 2 * ⟪x Q,y M Q⟫ =
    (M.m₂+M.m₃) * (left Q ^ 2 - right Q ^ 2) + (M.m₂-M.m₃)*‖x Q‖^2 at hd
  have hp := mul_nonneg hx.le (norm_nonneg (y M Q))
  have hr : left Q + ‖x Q‖ = right Q ∨ left Q + right Q = ‖x Q‖ ∨
      ‖x Q‖ + right Q = left Q := line_distances hl
  refine ⟨ho,?_,?_⟩
  · intro h
    rcases hr with h₁|h₁|h₁
    · rw [← h₁] at hd
      have hn : ⟪x Q,y M Q⟫ ≤ 0 := by
        linarith only [hd,mul_pos M.h₃ (sq_pos_of_pos hx),
          mul_pos (add_pos M.h₂ M.h₃) (mul_pos ha hx)]
      have hv : c * cosine M Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le (div_nonpos_of_nonpos_of_nonneg hn hp)
      exact False.elim ((abs_pos.mpr h.ne').not_ge (hc ▸ hv))
    · linarith only [hs.1,hb,h₁]
    exact h₁.symm
  intro h
  rcases hr with h₁|h₁|h₁
  · exact h₁.symm
  · linarith only [hs.1,hb,h₁]
  rw [← h₁] at hd
  have hn : 0 ≤ ⟪x Q,y M Q⟫ := by
    linarith only [hd,mul_pos M.h₂ (sq_pos_of_pos hx),
      mul_pos (add_pos M.h₂ M.h₃) (mul_pos hb hx)]
  have hv : c * cosine M Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (div_nonneg hn hp)
  exact False.elim ((abs_pos.mpr h.ne).not_ge (hc ▸ hv))

lemma small_scale (Q : Bodies E) (ha : 0 < a) : SmallPair (a • Q) ↔ SmallPair Q := by
  simp only [SmallPair,scale_x,left,right,Prod.smul_fst,Prod.smul_snd,← smul_sub,
    norm_smul,Real.norm_of_nonneg ha.le,mul_lt_mul_iff_right₀ ha]

variable [CompleteSpace E] {Z : ι → Bodies E}

theorem endpoint (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0)) :
    ∀ᶠ i in L, lineup (landing M (Z i)) ∧ SmallPair (landing M (Z i)) := by
  choose D' hq ht hf using fun i => normalize M (hz i)
  have hε' (i) : (D' i).ε = ratio M (Z i) := by
    rw [ReleaseData.ε,hq,scale_radius _ _ (inv_pos.mpr (inner_pos (hz i))),ratio,
      mul_inv,inv_inv,div_eq_mul_inv]
  have H : Remote L D' := by simp only [Remote,hε']; exact he
  filter_upwards [H.separation] with i hi
  obtain ⟨q,v,_,G,hg⟩ := landing_spec M (hz i)
  refine ⟨by rw [← hg]; exact G.line,?_⟩
  apply (small_scale _ (inv_pos.mpr (inner_pos (hz i)))).mp
  have hs := hi _ (right_mem_Icc.mpr (D' i).first.time.le)
  rw [hf] at hs
  exact ⟨hs.1,hs.2.1⟩

theorem middle_body (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => cosine M (Z i)) L (𝓝 c)) (hp : |c| ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ i in L, InOrder (landing M (Z i)) c := by
  filter_upwards [endpoint M hz he,(oblique M hz he hc hp).order] with i hi hh
  exact line_order M hi.1 hi.2 hh.1 hh.2

end Far

end ThreeBody.Release
