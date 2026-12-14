module

public import ThreeBody.SpatialTidalField

/-! # A positive lower bound on the speed of the outward motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

lemma gap_rate (b : Bounds M) (h : b.Zone (f t)) (hf : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s => b.gap (f s)) (Flyout.speed M (f t) (deriv f t)) t :=
  (Newton.Transport.length_deriv (Flyout.offset_deriv M hf) h.radius).sub_const _

lemma speed_rate (h : b.Zone (f t)) (hf : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (M.accel (f t)) t) :
    HasDerivAt (fun s => Flyout.speed M (f s) (deriv f s)) (Flyout.rate M (f t) (deriv f t)) t := by
  have hp := h.radius
  have hh := ((Flyout.offset_deriv M hf).inner ℝ (Flyout.offset_deriv M ha)).div
    (Newton.Transport.length_deriv (Flyout.offset_deriv M hf) hp) hp.ne'
  convert! hh using 1
  rw [Flyout.rate,real_inner_self_eq_norm_sq]
  unfold Flyout.speed Early.outward
  field_simp
  ring

lemma rate_ge (h : b.Zone P) (Z : Triple3) :
    -(M.G*M.total/b.gap P^2) ≤ Flyout.rate M P Z := by
  have ha := (abs_le.mp ((Early.projection _ _ h.radius).trans h.force)).1
  have hb : (Flyout.speed M P Z)^2 ≤ ‖Flyout.offset M Z‖^2 := by
    simpa only [Flyout.speed,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (Flyout.offset M Z) h.radius) 2
  exact ha.trans (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) (norm_nonneg _)))

lemma surplus_rate (h : b.Zone (f t)) (hf : HasDerivAt f (deriv f t) t)
    (ha : HasDerivAt (deriv f) (M.accel (f t)) t) (hs : 0 ≤ Flyout.speed M (f t) (deriv f t)) :
    ∃ w, HasDerivAt (fun u => b.surplus (f u) (deriv f u)) w t ∧ 0 ≤ w := by
  have he := (hasDerivAt_const t (2*(M.G*M.total))).div (b.gap_rate h hf) h.outer.ne'
  refine ⟨2*Flyout.speed M (f t) (deriv f t)*(Flyout.rate M (f t) (deriv f t)+M.G*M.total/b.gap (f t)^2),?_,
    mul_nonneg (by positivity) (by linarith only [rate_ge h (deriv f t)])⟩
  convert! ((speed_rate h hf ha).pow 2).sub he using 1
  norm_num
  ring

lemma Zone.fast (h : b.Zone P) (hs : 0 ≤ Flyout.speed M P Z) (hc : b.v^2 ≤ b.surplus P Z) :
    b.v < Flyout.speed M P Z := by
  have hh := h.outer
  have hf := mul_pos M.grav M.total_pos
  have hp : 0 < 2*(M.G*M.total)/b.gap P := by positivity
  unfold surplus at hc
  by_contra! hn
  linarith only [hc,hp,pow_le_pow_left₀ hs hn 2]

end Bounds

end Tidal

end ThreeBody.Space
