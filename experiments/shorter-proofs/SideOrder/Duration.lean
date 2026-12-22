module

public import SideOrder.Order

/-! # A finite deadline from the rate of contraction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

def closing (σ : ℝ) (Q V : Bodies Plane) := -(R σ Q V) / S σ Q

private lemma riccati {f d : ℝ → ℝ} (h : s < T)
    (hf : ∀ u ∈ Icc s T, HasDerivAt f (d u) u)
    (hd : ∀ u ∈ Ioo s T, f u ^ 2 < d u) :
    f s < f T ∧ (0 < f s → T < s + (f s)⁻¹) := by
  have inc {t : ℝ} (ht : t ∈ Ioc s T) : f s < f t :=
    grow ht.1 (fun u hu => hf u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => (sq_nonneg _).trans_lt (hd u ⟨hu.1,hu.2.trans_le ht.2⟩))
  refine ⟨inc ⟨h,le_rfl⟩,fun hp => ?_⟩
  have pos {t : ℝ} (ht : t ∈ Icc s T) : 0 < f t := by
    rcases ht.1.eq_or_lt with he|he
    · rwa [← he]
    exact hp.trans (inc ⟨he,ht.2⟩)
  have less := grow h (fun u hu =>
    (((hf u hu).inv (pos hu).ne').add (hasDerivAt_id' u)).neg) fun u hu => by
      have hu' := pos (Ioo_subset_Icc_self hu)
      rw [neg_pos,neg_div,neg_add_lt_iff_lt_add,add_zero,lt_div_iff₀ (sq_pos_of_pos hu'),one_mul]
      exact hd u hu
  change -((f s)⁻¹ + s) < -((f T)⁻¹ + T) at less
  linarith only [less, inv_pos.mpr (pos (right_mem_Icc.mpr h.le))]

lemma Arc.time (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (h : s < T) (hT : 0 < S σ (q T))
    (hi : v s = 0 ∨ inward σ (q s) (v s))
    (ho : ∀ t ∈ Ioo s T, sorted (q t)) :
    closing σ (q s) (v s) < closing σ (q T) (v T) ∧
    (0 < closing σ (q s) (v s) → T < s + (closing σ (q s) (v s))⁻¹) := by
  have onI : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  have pos (u : ℝ) (hu : u ∈ Icc s T) : 0 < S σ (q u) := by
    rcases hu.2.eq_or_lt with he|he
    · rwa [he]
    exact H.positive u ⟨hs.trans hu.1,he⟩
  have hd (u : ℝ) (hu : u ∈ Icc s T) :=
    ((R_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))).neg.div
      (S_deriv σ (H.speed u (onI hu))) (pos u hu).ne')
  refine riccati h hd ?_
  intro u hu
  have hw := Ioo_subset_Icc_self hu
  obtain ⟨hp,_,_,hk⟩ := (H.gain hm hs hu.2.le hu.1
    (fun w h => ho w ⟨h.1,h.2.trans hu.2⟩) hi).1
  have hc := (factors M (H.free u (onI hw)) (ho u hu).1 (ho u hu).2).2.2
  have hr := neg_pos.mp hp
  have hprod := mul_neg_of_neg_of_pos hr (show 0 < K σ (q u) (v u) by linarith)
  simp only [Pi.div_apply,Pi.neg_apply]
  rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos (pos u hw)),neg_sq]
  linarith only [cross σ (q u) (v u),hprod,mul_pos hc (sq_pos_of_pos (pos u hw))]

end ThreeBody.Release.Planar
