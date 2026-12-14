module

public import ThreeBody.SpatialBurrauMarkRates

/-! # Comparing a bounded branch with the mean orbital frequency -/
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

namespace Anomaly
variable {u v : ℝ → E} {N : E}

def reading (j : ℝ) (N x y : E) :=
  2 * gap j (a₀ N x y) (b₀ N x y) (c₀ N x y) - offset x y

lemma Bound.range (h : Bound x y) (j : ℝ) (N : E) :
    -(π+1) < reading j N x y ∧ reading j N x y < π+1 := by
  have hb (a b c : ℝ) : -(π/2) < gap j a b c ∧ gap j a b c < π/2 :=
    ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
  unfold reading
  constructor <;> linarith only [hb (a₀ N x y) (b₀ N x y) (c₀ N x y),abs_le.mp h.unit.2.2]

lemma projection_rate (hu : HasDerivAt u x t) (N : E) :
    HasDerivAt (fun s => ⟪N,u s⟫) ⟪N,x⟫ t := by
  simpa using (hasDerivAt_const t N).inner ℝ hu

lemma reading_rate (h : Bound (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t)
    (hk : 0 < horiz L L) (hj : j = 1 ∨ j = -1)
    (hs : 1/6 ≤ j*det (u t) (v t))
    (hn : ¬ (det L (u t) = 0 ∧ 0 < horiz L (u t))) :
    ∃ w : ℝ, HasDerivAt (fun s => reading j (axis L) (u s) (v s)) w t ∧
      9/2 - 283*‖W‖ ≤ w := by
  have ha := projection_rate (cos_rate h hu hv) (axis L)
  have hb := projection_rate (sin_rate h hu hv) (axis L)
  have hc := projection_rate (ecc_rate h.pos hu hv) (axis L)
  rw [inner_add_right,real_inner_smul_right] at ha hb
  have hh := h.safety hk
  have hg := gap_rate (F:=fun s => a₀ (axis L) (u s) (v s))
    (G:=fun s => b₀ (axis L) (u s) (v s)) (H:=fun s => c₀ (axis L) (u s) (v s))
    (ω:=omega (u t) (v t)) (η:=⟪axis L,driftC (u t) (v t) W⟫)
    (ζ:=⟪axis L,driftS (u t) (v t) W⟫) (χ:=⟪axis L,drift (u t) (v t) W⟫)
    hj hh ha hb hc (fun eq => hn (h.oriented hk hj hs eq.1 eq.2))
  refine ⟨_,(hg.const_mul 2).sub (offset_rate h hu hv),?_⟩
  have hm := (mark hj hh).error_le (η:=⟪axis L,driftC (u t) (v t) W⟫)
    (ζ:=⟪axis L,driftS (u t) (v t) W⟫) (χ:=⟪axis L,drift (u t) (v t) W⟫)
  have hp := projected (axis_norm hk)
  linarith only [(abs_le.mp hm).1,h.frequency,(abs_le.mp (h.driftQ_le W)).2,
    (hp _).trans (h.driftC_le W),(hp _).trans (h.driftS_le W),(hp _).trans (h.drift_le W)]

end Anomaly

end Burrau

end ThreeBody.Space
