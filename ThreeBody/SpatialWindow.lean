module

public import ThreeBody.SpatialOutside

/-! # Only the elapsed time and the separation up to the current visit are needed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

lemma visit (H : Run M e z) {f : ℝ → E} {F : ℝ → E} {g : ℝ → ℝ}
    (hg : Continuous g) (hs : 0 ≤ S) (ht : S ≤ T) (hd : g T ≤ d)
    (hc : ∀ u ∈ Icc S T, g u ≤ d → ContinuousAt f u)
    (hf : ∀ u ∈ Icc S T, g u ≤ d → Clear z u → HasDerivAt f (tick M e (z u) • F u) u)
    (hb : ∀ u ∈ Icc S T, g u ≤ d → Clear z u → ‖F u‖ ≤ b)
    (he : ∀ u ∈ Icc S T, g u = d → ‖f u‖ ≤ a)
    (hb' : 0 ≤ b) (hT : clock M e z T ≤ c) :
    ‖f T‖ ≤ max ‖f S‖ a + b * c := by
  obtain ⟨s,hs',h₀,h⟩ := last_visit hg ht hd
  have hi := H.impulse (F := F) (f := f) (hs.trans hs'.1) hs'.2 hb'
    (fun u hu => (hc u ⟨hs'.1.trans hu.1,hu.2⟩ (h _ hu)).continuousWithinAt)
    (fun u hu => hf u ⟨hs'.1.trans hu.1.le,hu.2.le⟩ (h _ (Ioo_subset_Icc_self hu)))
    (fun u hu => hb u ⟨hs'.1.trans hu.1.le,hu.2.le⟩ (h _ (Ioo_subset_Icc_self hu)))
  have hi' : ‖f s‖ ≤ max ‖f S‖ a := by
    rcases h₀ with rfl|h₀
    · exact le_max_left _ _
    exact (he s hs' h₀).trans (le_max_right _ _)
  have hp := H.increasing.monotone (hs.trans hs'.1)
  rw [clock_zero] at hp
  have hh := mul_le_mul_of_nonneg_left ((sub_le_self _ hp).trans hT) hb'
  linarith only [hi,hi',hh,norm_sub_norm_le (f T) (f s)]

end Horizon

end ThreeBody.Space
