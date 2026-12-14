module

public import ThreeBody.SpatialTidalOutward

/-! # Integrating the perturbation without assuming a future angular lower bound -/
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

namespace Arc

lemma transfer (h : b.Arc f T t) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℝ → X} (ha : 0 ≤ a)
    (hr : ∀ s ∈ Icc T t, ∃ w, HasDerivAt m w s ∧ ‖w‖ ≤ a/b.gap (f s)^3) :
    ‖m t-m T‖ ≤ b.tail a (f T)-b.tail a (f t) := by
  refine displacement (g₀:=fun s => b.tail a (f s)) h.time ?_
  intro s hs
  obtain ⟨u,hu,hb⟩ := hr s hs
  obtain ⟨v,hv,hc⟩ := tail_rate (h.zone s hs) (h.velocity s hs) (h.restrict hs).rapid.le ha
  exact ⟨_,_,hu,hv,hb.trans hc⟩

theorem spin_change (h : b.Arc f T t) :
    ‖spin (f t) (deriv f t)-spin (f T) (deriv f T)‖ ≤
      b.tail b.torque (f T)-b.tail b.torque (f t) :=
  h.transfer (m:=fun u => spin (f u) (deriv f u)) b.torque_pos.le
    (fun s hs => ⟨_,spin_rate (h.velocity s hs) (h.force s hs),(h.zone s hs).torque_le⟩)

theorem rotation (h : b.Arc f T t) :
    b.j + b.tail b.torque (f t) ≤ ‖spin (f t) (deriv f t)‖ := by
  have hx := h.spin_change
  rw [norm_sub_rev] at hx
  linarith only [h.initial.rotating,
    (norm_sub_norm_le (spin (f T) (deriv f T)) (spin (f t) (deriv f t))).trans hx]

lemma working (h : b.Arc f T t)
    (he : ∀ s ∈ Icc T t, specific M (f s) (deriv f s) ≤ -(gm M/b.L)) :
    specific M (f t) (deriv f t) + b.tail b.work (f t) < -(gm M/b.L) := by
  have hh := h.transfer (m:=fun u => specific M (f u) (deriv f u)) b.work_pos.le (by
    intro s hs
    refine ⟨_,energy_rate (h.zone s hs) (h.velocity s hs) (h.force s hs),?_⟩
    rw [Real.norm_eq_abs]
    exact (h.zone s hs).work_le (he s hs))
  rw [Real.norm_eq_abs] at hh
  linarith only [(abs_le.mp hh).2,h.initial.binding]

theorem bound (h : b.Arc f T t) :
    specific M (f t) (deriv f t) < -(gm M/b.L) := by
  have h0 := b.cost_nonneg b.work_pos.le (f T)
  let q := fun s => -(gm M/b.L) - specific M (f s) (deriv f s)
  refine sub_pos.mp (strict_prefix (q:=q) h.time (sub_nonneg.mpr ?_) ?_ ?_)
  · linarith only [h0,h.initial.binding]
  · exact fun s hs => continuousAt_const.sub
      (energy_rate (h.zone s hs) (h.velocity s hs) (h.force s hs)).continuousAt
  intro s hs hh
  apply sub_pos.mpr
  have he := (h.restrict hs).working (fun u hu => sub_nonneg.mp (hh u hu))
  exact lt_of_le_of_lt (le_add_of_nonneg_right (b.cost_nonneg b.work_pos.le _)) he

theorem inside (h : b.Arc f T t) : b.minimum < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < b.L :=
  interior h.bound ((le_add_of_nonneg_right (b.cost_nonneg b.torque_pos.le _)).trans h.rotation)

end Arc

end Bounds

end Tidal

end ThreeBody.Space
