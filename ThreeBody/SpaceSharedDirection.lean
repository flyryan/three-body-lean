module

public import ThreeBody.SpaceSharedLocal

/-! # One side of the grid suffices for each signed physical target -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

variable {δ : ℝ}

def direction (T : ℝ) : Bool := decide (T < 0)

lemma along_abs (back : Bool) (s : ℝ) : |along back s| = |s| := by
  cases back <;> simp [along]

lemma along_sub (back : Bool) (s t : ℝ) : along back (s-t) = along back s - along back t := by
  cases back <;> simp [along,neg_sub]
  ring

lemma along_center (back : Bool) (δ : ℝ) (j : ℕ) :
    along back (Steps.center δ back j) = (j:ℝ)*pitch δ := by
  cases back <;> simp [along,center_eq]

lemma side_eq (H : Run M e z) (ht : stamp (globe M e z s) = T) :
    along (direction T) s = |s| := by
  by_cases h : T < 0
  · have hs : s < 0 := H.globe_strict.lt_iff_lt.mp (by
      change stamp (globe M e z s) < stamp (globe M e z 0)
      rwa [ht,read_zero H])
    rw [direction,decide_eq_true h,abs_of_neg hs]
    rfl
  have hs : 0 ≤ s := H.globe_strict.le_iff_le.mp (by
    change stamp (globe M e z 0) ≤ stamp (globe M e z s)
    rw [read_zero H,ht]
    exact le_of_not_gt h)
  rw [direction,decide_eq_false h,abs_of_nonneg hs]
  rfl

lemma locate_side (hd : 0 < δ) (hs : |s| ≤ L) (hside : along back s = |s|) :
    ∃ j : ℕ, ∃ u : ℝ, (j:ℝ) ≤ aim δ L ∧ |u| < 1/3 ∧
      Steps.center δ back j + expanded δ u = s ∧
      |along back s - (j:ℝ)*pitch δ| ≤ pitch δ / 2 := by
  obtain ⟨c,j,hj,hc⟩ := closest hd hs
  have hm : |Steps.center δ c j| = (j:ℝ)*pitch δ := by
    rw [← along_abs c,along_center,abs_of_nonneg (mul_nonneg (by positivity) (pitch_pos hd).le)]
  have hh := (abs_abs_sub_abs_le s (Steps.center δ c j)).trans hc
  rw [hm,←hside] at hh
  have he : |s - Steps.center δ back j| ≤ pitch δ / 2 := by
    rw [← along_abs back,along_sub,along_center]
    exact hh
  exact ⟨j,_,hj,residual_third hd he,by rw [expanded_compressed hd,add_sub_cancel],hh⟩

lemma prior_center (hd : 0 < δ) (hh : h < 1/12) (hj : j < k)
    (hk : |along back s - (k:ℝ)*pitch δ| ≤ pitch δ/2) :
    δ/2*h ≤ along back s - along back (Steps.center δ back j) := by
  have hn : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
  have ha : h ≤ 1/2 := by linarith only [hh]
  rw [along_center]
  linarith only [mul_le_mul_of_nonneg_right hn (pitch_pos hd).le,
    (abs_le.mp hk).1, pitch_lower hd, mul_le_mul_of_nonneg_left ha hd.le]

lemma following_center (hd : 0 < δ) (hj : k < j)
    (hk : |along back s - (k:ℝ)*pitch δ| ≤ pitch δ/2) :
    along back s ≤ along back (Steps.center δ back j) := by
  have hn : (k:ℝ)+1 ≤ j := by exact_mod_cast hj
  have hp := pitch_pos hd
  rw [along_center]
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,(abs_le.mp hk).2,hp]

end Shared
end Horizon

end ThreeBody.Space
