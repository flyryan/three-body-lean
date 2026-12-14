module

public import ThreeBody.SpatialBurrauOrientedRay

/-! # Half-angle rates between successive visits to a prescribed ray -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

lemma horizontal_id (L x : E) :
    horiz L x ^ 2 + det L x ^ 2 = horiz L L * horiz x x := by
  unfold horiz det
  ring

lemma horizontal_cross (L x y : E) :
    det L x * horiz L y - horiz L x * det L y = -(det x y) * horiz L L := by
  unfold horiz det
  ring

lemma window_rate {g : ℝ → E} (h : HasDerivAt g y t) (hk : 0 < horiz L L)
    (hc : 0 < horiz (g t) (g t))
    (hn : ¬ (det L (g t) = 0 ∧ 0 < horiz L (g t))) :
    HasDerivAt (fun u => phaseGap (horiz L (g u)) (det L (g u)))
      (-det (g t) y/(2*horiz (g t) (g t))) t := by
  have hx : HasDerivAt (fun u => horiz L (g u)) (horiz L y) t :=
    ((coord_deriv h 0).const_mul (L 0)).add ((coord_deriv h 1).const_mul (L 1))
  have hy : HasDerivAt (fun u => det L (g u)) (det L y) t :=
    ((coord_deriv h 1).const_mul (L 0)).sub ((coord_deriv h 0).const_mul (L 1))
  have hr := phase_rate hx hy (by rw [horizontal_id];exact mul_pos hk hc) hn
  rw [horizontal_cross,horizontal_id] at hr
  convert! hr using 1
  field_simp

/-- A branch of half the polar angle cannot increase (or decrease)
this fast over the full window without crossing the missing ray. -/
lemma window_branch {p₀ : ℝ → ℝ} (hδ : c = 1 ∨ c = -1)
    (hb : ∀ t, -(π/2) < p₀ t ∧ p₀ t < π/2)
    (hd : ∀ t ∈ Icc s (s+151), ∃ v : ℝ, HasDerivAt p₀ v t ∧ 1/48 ≤ c*v) :
    False := by
  have hc : c*p₀ s - s/48 ≤ c*p₀ (s+151) - (s+151)/48 := by
    apply increase (p₀:=fun t => c*p₀ t-t/48) (by linarith)
    intro t ht
    obtain ⟨v,h,hv⟩ := hd t ht
    refine ⟨_,(h.const_mul c).sub ((hasDerivAt_id' t).div_const 48),?_⟩
    exact sub_nonneg.mpr hv
  rcases hδ with h|h <;> rw [h] at hc <;>
    linarith only [hc,hb s,hb (s+151),Real.pi_lt_d4]

end Burrau

end ThreeBody.Space
