module

public import ThreeBody.EscapeLift

/-! # A single reference motion reaches every prescribed positive height -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

namespace Scalar

def box (R : ℝ) : Set State :=
  (Icc (-3) 3 ×ˢ Icc (-1) 1 ×ˢ Icc 0 (32*R) ×ˢ Icc 0 4 ×ˢ Icc (-5) 0) ∩
    {x : State | 1/2 ≤ d x}

lemma compact_box (R : ℝ) : IsCompact (box R) :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))).inter_right (isClosed_le continuous_const d_cont)

lemma box_region (R : ℝ) : box R ⊆ regular :=
  fun _ hx => show 0 < d _ from lt_of_lt_of_le (by norm_num) hx.2

lemma box_end {R : ℝ} {z : ℝ → State} (ht : 0 ≤ T) (hr : T ≤ R) (hz : z 0 = start)
    (H : FlowPiece field (· ∈ regular) T z) : z T ∈ box R := by
  have G := (from_flow hz H).rising
  have hi := right_mem_Icc.mpr ht
  exact ⟨⟨abs_le.mp (G.root_bound hi),abs_le.mp (G.speed_bound hi),
      ⟨G.height hi,(G.height_upper hi).trans (mul_le_mul_of_nonneg_left hr (by norm_num))⟩,
      ⟨(G.Q_pos hi).le,(G.slow hi).trans (by norm_num)⟩,
      ⟨G.energy_min hi,(G.binding hi).le.trans (by norm_num)⟩⟩,G.clearance hi⟩

end Scalar

/-- One and the same regularized solution works at every nonnegative time. -/
theorem reference_global :
    ∃ a b Y Q h : ℝ → ℝ, ∀ T ≥ 0, Reference a b Y Q h T := by
  obtain ⟨z,h₀,h⟩ := global_flow Scalar.regular_open Scalar.smooth Scalar.start_ok
    (fun R _ => ⟨_,Scalar.compact_box R,Scalar.box_region R,
      fun ht hr hz H => Scalar.box_end ht hr hz H⟩)
  exact ⟨_,_,_,_,_,fun T ht => Scalar.from_flow h₀ (h T ht)⟩

/-- Any clock after 3 + 42 R is enough. No lower bound on the inner
gap is assumed, and no division by the inner gap is used after the cut. -/
theorem reference (R : ℝ) (hR : 0 < R) :
    ∃ T > 0, ∃ a b Y Q h : ℝ → ℝ, Reference a b Y Q h T ∧
      R < Y T ∧ 1/3 < Q T ∧ a T ^ 2 < 40 := by
  obtain ⟨a,b,Y,Q,h,A⟩ := reference_global
  let T := 4+42*R
  have ht : 0 < T := by unfold T; positivity
  have H := A T ht.le
  have hi := right_mem_Icc.mpr ht.le
  refine ⟨T,ht,a,b,Y,Q,h,H,?_,H.rising.strictly_up hi,(H.rising.size hi).trans (by norm_num)⟩
  have hy := H.rising.height_lower hi
  unfold T at *
  linarith only [hy]

end ThreeBody.Release.Escape
