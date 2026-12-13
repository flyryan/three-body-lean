module

public import ThreeBody.SpaceMeterQuarter

/-! # Cubic physical-time gain, including an exact binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

lemma rate_lower (i : Fin 3) (hb : 0 < b) (ht : 0 < t) (hh : 0 < v.2.2)
    (hh' : v.2.2 ≤ 1)
    (hi : strength M b/16*t ≤ ‖root i v‖)
    (hj : b/8 ≤ edge (i+1) v) (hk : b/8 ≤ edge (i+2) v) :
    4*gain M b*t^2 ≤ ell v / v.2.2 := by
  have hp := strength_pos M hb
  have hg := gain_pos M hb
  have hs : b/8 ≤ R v.1 := by
    rw [length_sum i]
    linarith only [hj,hk,hb,show 0 ≤ edge i v from sq_nonneg _]
  rw [le_div_iff₀ hh]
  refine (mul_le_of_le_one_right (by positivity) hh').trans ?_
  rw [ell,volume_product i,
    show 4*gain M b*t^2 = (b/8)*((strength M b/16*t)^2*(b/8)*(b/8)) by unfold gain; ring,
    show edge i v = ‖root i v‖^2 from rfl]
  have hr := R_nonneg v.1
  have he : 0 ≤ edge (i+1) v := sq_nonneg _
  gcongr

lemma good_quarter (H : Run M e z) (hb : 0 < b)
    (hs : b ≤ barrier (globe M e z s)) (ht : 0 < t) (hr : t ≤ radius M e b) :
    ∃ a, s ≤ a ∧ a+t/4 ≤ s+t ∧ ∀ y ∈ Icc a (a+t/4),
      4*gain M b*t^2 ≤ ell (globe M e z y) / (globe M e z y).2.2 := by
  obtain ⟨i,hj,hk,h₀⟩ := initial H hb hs
  have hd (r : ℝ) : HasDerivAt (fun y => root i (globe M e z y))
      (root i (sphereField M e (globe M e z r))) r := root_deriv i (H.globe_deriv r)
  obtain ⟨a,ha,ha',hnear⟩ := quarter hd (fieldWeight_pos M e) (strength_pos M hb)
    ht (radius_small hb hr) h₀
    (fun _ hx => (root_change i _ _).trans (movement H hx))
    (fun _ hx => field_change H i hx)
  refine ⟨a,ha,ha',fun y hy => ?_⟩
  have h : y ∈ Icc s (s+t) := ⟨ha.trans hy.1,hy.2.trans ha'⟩
  exact rate_lower i hb ht (globe_positive _ _ _ _) (height_le _ _) (hnear _ hy)
    (keep_edge H hr hj h) (keep_edge H hr hk h)

/-- Every sufficiently short interval, whether or not it contains a
binary contact, makes quantitatively bounded progress in physical time. -/
theorem cubic (H : Run M e z) (hb : 0 < b) (_hb1 : b ≤ 1)
    (hs : b ≤ barrier (globe M e z s)) (ht : 0 < t) (hr : t ≤ radius M e b) :
    gain M b * t^3 ≤ stamp (globe M e z (s+t)) - stamp (globe M e z s) := by
  let f := fun x => stamp (globe M e z x)
  let g := fun x => ell (globe M e z x) / (globe M e z x).2.2
  obtain ⟨a,ha,ha',h⟩ := good_quarter H hb hs ht hr
  have hd (x : ℝ) : HasDerivAt f (g x) x :=
    clock_rate (H.globe_deriv x) (globe_positive _ _ _ _)
  have hlt : a < a+t/4 := by linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hlt
    (fun _ _ => (hd _).continuousAt.continuousWithinAt) (fun _ _ => hd _)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  have h₀ : 4*gain M b*t^2 ≤ g x := h x (Ioo_subset_Icc_self hx)
  have h₁ : f s ≤ f a := H.globe_strict.monotone ha
  have h₂ : f (a+t/4) ≤ f (s+t) := H.globe_strict.monotone ha'
  change _ ≤ f (s+t) - f s
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right h₀ (sub_pos.mpr hlt).le]

end Meter

end ThreeBody.Space
