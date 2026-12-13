module

public import ThreeBody.SpatialMargins

/-! # A uniform test on the finite grid, including when the clock rate is zero -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

lemma uniform_bracket (H : Run M e z) (hm : Margins M e T ε b h d)
    (hb : b ≤ (refocus M e z s u).2.2) (hs : b ≤ barrier (refocus M e z s u))
    (ht : stamp (refocus M e z s u) = T)
    (hl : (l:ℝ)+h ≤ u) (hr : u+h ≤ (r':ℝ)) (hw : (r':ℝ)-l = 3*h)
    (hi : edgeBound l r' ≤ 1/2)
    (hA : ‖refocus M e z s l-A‖ ≤ d) (hB : ‖refocus M e z s r'-B‖ ≤ d) :
    Bracket T ε d l r' A B := by
  have h₁ : (l:ℝ) < u := by linarith only [hl,hm.mesh]
  have h₂ : u < (r':ℝ) := by linarith only [hr,hm.mesh]
  have hu := (inside_edge (show u ∈ Icc (l:ℝ) r' from ⟨h₁.le,h₂.le⟩)).trans hi
  have hX := close_height (H.window s) hm hb hu ((edge_left _ _).trans hi)
    (abs_le.mpr ⟨by linarith only [hw,h₁,h₂],by linarith only [hw,h₂]⟩)
  have hY := close_height (H.window s) hm hb hu ((edge_right _ _).trans hi)
    (abs_le.mpr ⟨by linarith only [hw,h₁],by linarith only [hw,h₁,h₂]⟩)
  have hg := clock_separation H hm.pos hm.mesh hs ht hl hr hi
  have ha := signs hm hX hY hg.1 hg.2 hA hB
  have hΔ : span d l r' < requiredRadius (refocus M e z s u).2.2 ε := by
    rw [span,hw,show 12*(3*h) = 36*h by ring]
    exact hm.fits.trans_le (radius_mono hm.pos hb hm.tol)
  obtain ⟨h₃,h₄,h₅⟩ := radius_suffices hm.tol (hm.pos.trans_le hb) hΔ
    ((sphere_height_sub _ _).trans (Steps.spread (H.window s) h₁.le h₂.le hi hA))
  exact ⟨by exact_mod_cast h₁.trans h₂,hi,ha.1,ha.2,h₃,h₄,h₅⟩

/-- A successful trial with the parameters shown, no matter which local rounding
errors were made within the allowed tolerances. -/
def Certain (M : Masses) (e : ℝ) (I : Sphere) (T ε : ℝ)
    (back : Bool) (m bits : ℕ) (l r : ℚ) :=
  ∀ A B, Probe M e I back m bits l A → Probe M e I back m bits r B →
    Bracket T ε ((1/2:ℝ)^bits) l r A B

theorem Certain.accept (hc : Certain M e A T ε back m bits l r') :
    Accept M e A T ε back m bits l r' :=
  hc _ _ (endpoint_valid _ _ _ _ _ _ _) (endpoint_valid _ _ _ _ _ _ _)

end Horizon

end ThreeBody.Space
