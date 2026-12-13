module

public import ThreeBody.SpaceArithField

/-! # A simultaneous first-exit estimate with growing coordinate radii -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

def weight (m : ℕ) (x : ℝ) := (1+x)^m

def slopeAt (m : ℕ) (x : ℝ) := (m:ℝ)*(1+x)^(m-1)

theorem weight_deriv (m : ℕ) (x : ℝ) : HasDerivAt (weight m) (slopeAt m x) x := by
  unfold weight
  simpa only [slopeAt,id_eq,mul_one,Pi.pow_def] using!
    (((hasDerivAt_id x).const_add 1).pow m)

lemma weight_bounds (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    1 ≤ weight m x ∧ weight m x ≤ (2:ℝ)^m := by
  refine ⟨one_le_pow₀ (by linarith [hx.1]),?_⟩
  exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _

lemma weight_slope (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    (m:ℝ) * weight m x ≤ 2 * slopeAt m x := by
  cases m with
  | zero => simp [slopeAt]
  | succ m =>
    simp only [slopeAt,Nat.add_sub_cancel,weight,pow_succ]
    have h := mul_le_mul_of_nonneg_left (show 1+x ≤ 2 by linarith [hx.2])
      (show 0 ≤ ((m+1:ℕ):ℝ)*(1+x)^m by have := hx.1; positivity)
    linarith only [h]

lemma comparison {f g : ℝ → ℝ} {b r : ℝ} (hr : 0 ≤ r) (h₀ : f 0 < r)
    (hb : b ∈ Ioc (0:ℝ) 1) (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo 0 b, 2 * g t ≤ (m:ℝ)*r*weight m t) :
    f b < r * weight m b := by
  let F := fun t => f t - r * weight m t
  let G := fun t => g t - r * slopeAt m t
  have hF (t : ℝ) : HasDerivAt F (G t) t :=
    (hd t).sub ((weight_deriv m t).const_mul r)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  obtain ⟨u,hu,hm⟩ := exists_hasDerivAt_eq_slope F G hb.1 hc.continuousOn (fun t _ => hF t)
  have hs := mul_le_mul_of_nonneg_left
    (weight_slope m (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1.le,hu.2.le.trans hb.2⟩)) hr
  have hn : G u ≤ 0 := by dsimp [G]; linarith only [hs,hg u hu]
  rw [hm, div_le_iff₀ (sub_pos.mpr hb.1),zero_mul] at hn
  have h0 : F 0 < 0 := by simpa [F,weight] using sub_neg.mpr h₀
  exact sub_neg.mp ((sub_nonpos.mp hn).trans_lt h0)

/-- A local derivative check conditional on the entire moving enclosure
suffices. No bound is needed outside the enclosure. -/
theorem tube {ι : Type*} [Finite ι] {f g : ι → ℝ → ℝ} {w : ι → ℝ}
    (h₀ : ∀ i, |f i 0| < w i)
    (hd : ∀ i t, HasDerivAt (f i) (g i t) t)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1, (∀ i, |f i t| < w i * weight m t) →
      ∀ i, 2 * |g i t| ≤ (m:ℝ) * w i * weight m t)
    (hx : x ∈ Icc (0:ℝ) 1) : ∀ i, |f i x| < w i * weight m x := by
  let D := ⋂ i, {t | |f i t| < w i * weight m t}
  have hD : IsOpen D := by
    apply isOpen_iInter_of_finite
    intro i
    have hf : Continuous (f i) := continuous_iff_continuousAt.mpr fun t => (hd i t).continuousAt
    exact isOpen_lt hf.abs (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (weight_deriv m t).continuousAt))
  have hz : 0 ∈ D := mem_iInter.mpr (fun i => by simpa [weight] using h₀ i)
  refine mem_iInter.mp (show x ∈ D from ?_)
  by_contra h
  obtain ⟨b,hb,hm⟩ := (isCompact_Icc.inter_right hD.isClosed_compl).exists_isLeast
    ⟨x,hx,h⟩
  have hn : b ≠ 0 := by rintro rfl; exact hb.2 hz
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hb.1.1 (Ne.symm hn),hb.1.2⟩
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 b) :=
    hg t ⟨ht.1,ht.2.trans_le hb'.2⟩ (mem_iInter.mp (show t ∈ D by
      by_contra ht'
      exact (not_le.mpr ht.2) (hm ⟨⟨ht.1.le,ht.2.le.trans hb'.2⟩,ht'⟩)))
  apply hb.2
  apply mem_iInter.mpr
  intro i
  have hpos := (abs_nonneg (f i 0)).trans (h₀ i).le
  have hu := comparison (m := m) hpos ((le_abs_self _).trans_lt (h₀ i)) hb' (hd i)
    (fun t ht => (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans (hbound t ht i))
  have hl := comparison (m := m) (f := fun t => -f i t) (g := fun t => -g i t)
    hpos ((neg_le_abs _).trans_lt (h₀ i)) hb' (fun t => (hd i t).neg)
    (fun t ht => (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)).trans (hbound t ht i))
  exact abs_lt.mpr ⟨neg_lt.mp hl,hu⟩

end Local

end ThreeBody.Space
