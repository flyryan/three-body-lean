module

public import ThreeBody.SpatialForecast

/-! # Re-expanding about any point of the same trajectory without resetting physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {X : Triple3} {i : Choices} {ε : ℝ} {l r : ℚ} {N : ℕ}

def refocus (M : Masses) (e : ℝ) (z : ℝ → Phase) (s u : ℝ) :=
  globe M e z (s + expanded (width M e) u)

lemma expanded_neg (δ u : ℝ) :
    expanded δ (-u) = -expanded δ u := by
  rw [expanded,expanded,←sub_eq_add_neg,sub_neg_eq_add,←inv_div (1+u) (1-u),Real.log_inv,mul_neg]

namespace Run
variable (H : Run M e z)
include H

theorem window (s : ℝ) :
    DiskData (refocus M e z s) (coeffs M e (globe M e z s)) := by
  let v := fun t => globe M e z (s+t)
  have hd (t : ℝ) : HasDerivAt v (sphereField M e (v t)) t :=
    (H.globe_deriv (s+t)).comp_const_add s t
  obtain ⟨F,hf,hb,hc,he⟩ := full_disk M e v hd (fun _ => globe_bound _ _ _ _)
  rw [show v 0 = globe M e z s by rw [show v 0 = globe M e z (s+0) from rfl,add_zero]] at hc
  refine ⟨bound_decode hc hf hb,fun _ hu => sum_decode hc hf hu (he _ hu),
    fun _ _ => globe_positive _ _ _ _,fun _ _ => globe_bound _ _ _ _,?_⟩
  intro a ha b hb' h
  exact H.globe_strict (add_lt_add_right (expanded_strict (width_pos M e) ha hb' h) s)

theorem window_domain (s : ℝ) :
    events (coeffs M e (globe M e z s)) = lifetime M e z := by
  ext T
  constructor
  · rintro ⟨u,hu,rfl⟩
    change stamp (evaluate _ u) ∈ _
    rw [(H.window s).agreement (abs_lt.mpr hu),refocus,globe_time]
    exact mem_range_self _
  rintro ⟨t,rfl⟩
  let u := compressed (width M e) (meter M e z t - s)
  have hu : |u| < 1 := compressed_inside _ _
  refine ⟨u,abs_lt.mp hu,?_⟩
  dsimp only
  rw [(H.window s).agreement hu,refocus,show expanded (width M e) u = meter M e z t - s
    from expanded_compressed (width_pos M e) _,add_sub_cancel,globe_time,H.access_meter]

theorem window_forecast (C : Certificate (coeffs M e (globe M e z s)) T ε l r N) :
    T ∈ lifetime M e z ∧
    ‖orbit M e z T - finiteEstimate M (coeffs M e (globe M e z s)) l r N‖ < ε := by
  obtain ⟨u,hu,rfl⟩ := C.attains (H.window s)
  have hh := C.sound (H.window s) M hu rfl
  rw [refocus,H.globe_positions] at hh
  refine ⟨?_,hh⟩
  rw [refocus,globe_time]
  exact mem_range_self _

theorem returns_to_origin (hu : |u| < 1) :
    evaluate (coeffs M e (diskPath M e z (-u))) u = pack (z 0) 0 := by
  rw [diskPath,(H.window _).agreement hu,refocus,expanded_neg,neg_add_cancel,H.globe_zero]

end Run

end ThreeBody.Space
