module

public import ThreeBody.SpaceMeterCubic

/-! # A two-sided accuracy test using only the state at the target -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

lemma edge_unit (i : Fin 3) (hv : ‖v‖ ≤ 1) : edge i v ≤ 1 := by
  rw [edge]
  exact pow_le_one₀ (norm_nonneg _) ((root_le i _).trans hv)

lemma perimeter_unit (hv : ‖v‖ ≤ 1) : R v.1 ≤ 3 := by
  rw [length_sum 0]
  linarith only [edge_unit 0 hv,edge_unit (0+1) hv,edge_unit (0+2) hv]

lemma perimeter_change (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |R v.1 - R w.1| ≤ 6*‖v-w‖ := by
  rw [length_sum 0,length_sum 0 w,abs_le]
  have h₀ := abs_le.mp (edge_change 0 hv hw)
  have h₁ := abs_le.mp (edge_change (0+1) hv hw)
  have h₂ := abs_le.mp (edge_change (0+2) hv hw)
  constructor <;> linarith

lemma barrier_change (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |barrier v - barrier w| ≤ 9*‖v-w‖ := by
  have hh : |v.2.2| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans ((norm_snd_le _).trans hv)
  rw [show barrier v - barrier w = v.2.2*(R v.1 - R w.1) +
    (v.2.2-w.2.2)*R w.1 by unfold barrier; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (R_nonneg w.1)]
  exact (add_le_add (mul_le_mul hh (perimeter_change hv hw) (abs_nonneg _) zero_le_one)
    (mul_le_mul (show |v.2.2-w.2.2| ≤ ‖v-w‖ by
      rw [← Real.norm_eq_abs]; exact (norm_snd_le (v-w).2).trans (norm_snd_le (v-w))) (perimeter_unit hw) (R_nonneg _) (norm_nonneg _))).trans_eq
      (by ring)

lemma left_barrier (H : Run M e z) (hs : b ≤ barrier (globe M e z s))
    (ht : 0 ≤ t) (hr : t ≤ radius M e (b/2)) :
    b/2 ≤ barrier (globe M e z (s-t)) := by
  have hx : s ∈ Icc (s-t) (s-t+t) := ⟨sub_le_self _ ht,by simp⟩
  have h := movement H hx
  have hn := norm_nonneg (globe M e z s - globe M e z (s-t))
  have hd := (abs_le.mp (barrier_change
    (globe_bound M e z s) (globe_bound M e z (s-t)))).2
  linarith only [hs,h,hn,hd,radius_large hr]

theorem two_sided (H : Run M e z) (hb : 0 < b)
    (hs : b ≤ barrier (globe M e z s)) (ht : 0 < t) (hr : t ≤ radius M e (b/2)) :
    gain M (b/2)*t^3 ≤ stamp (globe M e z (s+t)) - stamp (globe M e z s) ∧
    gain M (b/2)*t^3 ≤ stamp (globe M e z s) - stamp (globe M e z (s-t)) := by
  have hb' : 0 < b/2 := by positivity
  have hm := (half_le_self hb.le).trans hs
  have h₁ := hm.trans ((barrier_le_height _ _).trans (height_le _ _))
  have hl := cubic H hb' h₁ (left_barrier H hs ht.le hr) ht hr
  rw [sub_add_cancel] at hl
  exact ⟨cubic H hb' h₁ hm ht hr,hl⟩

/-- The independent point x may lie anywhere on the same trajectory.
Only the target s has a local barrier hypothesis. -/
theorem inverse (H : Run M e z) (hb : 0 < b)
    (hs : b ≤ barrier (globe M e z s)) (ht : 0 < t) (hr : t ≤ radius M e (b/2))
    (hx : |stamp (globe M e z x) - stamp (globe M e z s)| < gain M (b/2)*t^3) :
    |x-s| < t := by
  obtain ⟨h₁,h₂⟩ := two_sided H hb hs ht hr
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have ha : stamp (globe M e z (s-t)) < stamp (globe M e z x) := by
    linarith only [h₂,hl]
  have hb : stamp (globe M e z x) < stamp (globe M e z (s+t)) := by
    linarith only [h₁,hu]
  have h₃ := H.globe_strict.lt_iff_lt.mp ha
  have h₄ := H.globe_strict.lt_iff_lt.mp hb
  exact abs_lt.mpr ⟨by linarith only [h₃],by linarith only [h₄]⟩

end Meter

end ThreeBody.Space
