module

public import ThreeBody.SpaceFlyoutShootRates

/-! # A uniform bound on the drift of the eccentricity vector -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

namespace Chosen

variable (g : Chosen p k D f)
include g

lemma start_vector :
    lenz mass f 0 = (k^2/2-1) • base := by
  rw [RadialPhase.lenz_regular mass g.ordinary_at_zero,vector,g.run.position,
    g.run.velocity.deriv,initial_pair,velocity_pair,base_norm,norm_smul,normal_norm,
    real_inner_smul_right]
  have hx : ⟪base,normal⟫ = 0 := by simp [dot3,base,normal]
  norm_num [hx,Real.norm_eq_abs,gm,mass]

lemma rates (ht : 0 ≤ t) :
    HasDerivAt (lenz mass f) (response mass f t) t := by
  rcases ht.eq_or_lt with rfl|hu
  · exact RadialPhase.lenz_rate (g.physical le_rfl) g.ordinary_at_zero
  exact g.leg.vector_deriv hu

lemma impulse (ht : 0 ≤ t) :
    ‖response mass f t‖ ≤ 24 / clearance mass 2 f t ^ 3 := by
  have hd := g.tail.positive ht
  have hf := RadialPhase.field_estimate mass hd (g.tail.clear ht)
  have hh : ‖Bounds.field mass (f t)‖ ≤ 4 / clearance mass 2 f t ^ 3 := by
    apply hf.trans
    apply div_le_div_of_nonneg_right _ (pow_nonneg hd.le _)
    have hr : ‖pair (f t)‖ < 2 := g.tail.short t ht
    change 2*(1*1)*‖pair (f t)‖ ≤ _
    linarith
  apply (RadialPhase.reaction_bound (gm_pos mass) _ _ _).trans
  have hv : 4/gm mass * (‖pair (f t)‖ * ‖pair (deriv f t)‖) ≤ 6 := by
    have he : gm mass = 2 := by norm_num [gm,mass]
    rw [he]
    have hw : ‖pair (f t)‖ * ‖pair (deriv f t)‖ ≤ 3 := g.scaled_speed ht
    linarith only [hw]
  exact (mul_le_mul hv hh (norm_nonneg _) (by norm_num)).trans (by apply le_of_eq; ring)

lemma drift :
    ∃ x : E, Tendsto (lenz mass f) atTop (𝓝 x) ∧
      ∀ t ≥ 0, ‖x - lenz mass f t‖ ≤ 1/10000 := by
  obtain ⟨x,hx,hb⟩ := BoundedPair.power_tail (m := lenz mass f) (T:=0) (n:=2)
    (by decide) (by norm_num : (0:ℝ)<24) g.tail.pace
    (fun _ ht => g.tail.positive ht) g.tail.widen (fun _ ht => (g.tail.speed _ ht).le)
    (fun _ ht => g.tail.clear_rate g.run.flight ht) (fun _ ht => ⟨_,g.rates ht,g.impulse ht⟩)
  refine ⟨x,hx,fun t ht => (hb _ ht).trans ?_⟩
  have hp := g.tail.pace
  have hd := g.tail.positive ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num
  have h := mul_le_mul (pace_min g.fast)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 498) (g.clear ht) 2) (by norm_num) hp.le
  linarith only [h]

lemma steady (ht : 0 ≤ t) : ‖lenz mass f t + base‖ ≤ 1/1000 := by
  have ha : ‖lenz mass f 0 + base‖ ≤ 1/10000 := by
    rw [g.start_vector,show (k^2/2-1) • base + base = (k^2/2) • base by module,
      norm_smul_of_nonneg (by positivity),base_norm]
    nlinarith only [sq_lt_sq' (abs_lt.mp g.small).1 (abs_lt.mp g.small).2]
  obtain ⟨x,_,hy⟩ := g.drift
  have hx := hy _ ht
  rw [norm_sub_rev] at hx
  rw [show lenz mass f t + base =
    lenz mass f t - x + (x - lenz mass f 0) + (lenz mass f 0 + base) by abel]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hx (hy _ le_rfl))) ha).trans
    (by norm_num)

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
