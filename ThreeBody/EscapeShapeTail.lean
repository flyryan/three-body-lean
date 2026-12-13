module

public import ThreeBody.EscapeSides

/-! # Both ends converge to the same binary point of the unit shape sphere -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

open ThreeBody.Uniform
variable {Q : Bodies ℂ} {q w : ℝ → Bodies ℂ}

/-- Shape in which bodies one and two coincide, with a distinct third body. -/
def binaryPoint : Space3 := !₂[-1,0,0]

lemma binary_circle : binaryPoint ∈ circle := by
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,rfl⟩
  rw [norm3]
  change (-1:ℝ)^2 + 0^2 + 0^2 = 1^2
  norm_num

lemma binary_chord {z r : ℂ} (h : 0 < sizeSq z r) :
    ‖shape z r - binaryPoint‖^2 = 12 * ‖z‖^2 / sizeSq z r := by
  have hh (p : Space3) : ⟪p,binaryPoint⟫ = -p 0 := by
    rw [dot3]
    change p 0 * -1 + p 1 * 0 + p 2 * 0 = -p 0
    ring
  rw [norm_sub_sq_real,shape_unit h,binary_circle.1,hh]
  change 1^2 - 2 * -((3*‖z‖^2-4*‖r‖^2)/sizeSq z r) + 1^2 = _
  field_simp
  unfold sizeSq
  ring

theorem binary_iff {z r : ℂ} (h : 0 < sizeSq z r) :
    shape z r = binaryPoint ↔ z = 0 := by
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,binary_chord h,
    div_eq_zero_iff,mul_eq_zero,sq_eq_zero_iff,norm_eq_zero]
  simp [h.ne']

lemma observable_chord (h : Sundman.ordinary Q) :
    ‖bodyShape Q - binaryPoint‖^2 = 6 * d12 Q / sumSq Q := by
  rw [bodyShape,binary_chord (positive_size h),size_observed]
  change 12 * ‖leftGap Q‖^2 / (2 * sumSq Q) = 6 * ‖leftGap Q‖^2 / sumSq Q
  ring

lemma binary_limit {l : Filter ℝ} (ho : ∀ t, Sundman.ordinary (q t))
    (hb : ∃ L, ∀ t, ‖(q t).2.1 - (q t).1‖ ≤ L)
    (he : Tendsto (fun t => ‖(q t).2.2 - (q t).1‖) l atTop) :
    Tendsto (fun t => bodyShape (q t)) l (𝓝 binaryPoint) := by
  obtain ⟨L,hL⟩ := hb
  have hs : Tendsto (fun t => sumSq (q t)) l atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 he (√b)] with t ht
    have hu := pow_le_pow_left₀ (sqrt_nonneg b) ht 2
    have hb : b ≤ (√b)^2 := by
      rcases le_total b 0 with h|h
      · exact h.trans (sq_nonneg _)
      · exact le_of_eq (sq_sqrt h).symm
    unfold sumSq d12 d13 d23
    linarith only [hu,hb,sq_nonneg ‖(q t).2.1 - (q t).1‖,
      sq_nonneg ‖(q t).2.2 - (q t).2.1‖]
  have hn : Tendsto (fun t => ‖bodyShape (q t) - binaryPoint‖^2) l (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun t => ?_) (hs.const_div_atTop (6*L^2))
    rw [observable_chord (ho t)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL t) 2) (by norm_num))
      (by unfold sumSq d12 d13 d23; positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using hn.sqrt

theorem Physical.shape_limits (H : Physical M E ε q w) :
    Tendsto (fun t => bodyShape (q t)) atBot (𝓝 binaryPoint) ∧
    Tendsto (fun t => bodyShape (q t)) atTop (𝓝 binaryPoint) :=
  ⟨binary_limit H.ordinary H.bounded H.past₁,binary_limit H.ordinary H.bounded H.future₁⟩

theorem Physical.avoids_binary (H : Physical M E ε q w) (t : ℝ) :
    bodyShape (q t) ≠ binaryPoint := by
  rw [bodyShape,ne_eq,binary_iff (positive_size (H.ordinary t))]
  exact norm_pos_iff.mp (H.ordinary t).1

end ThreeBody.Release.Escape
