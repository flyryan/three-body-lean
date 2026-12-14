module

public import ThreeBody.SpaceEarlyForever

/-! # Finite travel times from the radial reserve. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
namespace Reach

lemma ordered (h : Reach f T t) (hs : s ∈ Icc T t) :
    ‖away (f s)‖ ≤ ‖away (f t)‖ := by
  have hi : Icc s t ⊆ Icc T t := Icc_subset_Icc_left hs.1
  exact increase (p₀:=fun x => ‖away (f x)‖) hs.2 (fun x hx =>
    ⟨_,radius_deriv (h.region _ (hi hx)).toRoom (h.velocity _ (hi hx)),h.forward _ (hi hx)⟩)

lemma lower_speed (h : Reach f T t) (hr : ‖away (f t)‖ ≤ b)
    (hv : v^2 ≤ 9/2+24/b) : v ≤ radial (f t) (deriv f t) := by
  have hd := (h.region t (right_mem_Icc.mpr h.time)).toRoom
  have hp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤24) hd.pos hr
  have hu := inverse_le hd.dist
  have hh := h.surplus
  unfold reserve at hh
  simp only [div_eq_mul_inv] at hv hu hp
  nlinarith only [hv,hu,hp,hh,h.speed]

lemma traverse (h : Reach f T t) (hs : s ∈ Icc T t)
    (ha : a ≤ ‖away (f s)‖) (hv : v^2 ≤ 9/2+24/b) (hd : b-a ≤ v*(t-s)) :
    b ≤ ‖away (f t)‖ := by
  by_contra! hh
  have hi : Icc s t ⊆ Icc T t := Icc_subset_Icc_left hs.1
  have hu := increase (p₀:=fun x => ‖away (f x)‖ - v*x)
    hs.2 (fun x hx => by
      have hp := (h.restrict (hi hx)).lower_speed ((h.ordered (hi hx)).trans hh.le) hv
      exact ⟨_,(radius_deriv (h.region _ (hi hx)).toRoom (h.velocity _ (hi hx))).sub
        ((hasDerivAt_id' x).const_mul v),by linarith only [hp]⟩)
  linarith only [hu,ha,hd,hh]

end Reach

end Early

end Burrau

end ThreeBody.Space
