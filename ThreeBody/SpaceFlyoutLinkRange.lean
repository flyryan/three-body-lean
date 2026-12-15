module

public import ThreeBody.SpaceFlyoutLinkClock

/-! # The new pair clock covers the whole forward ray -/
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
namespace Slow

variable (H : Follows M e D f z) (hf : Ici 0 ⊆ D)
include H hf

lemma shown_edges (hs : 0 ≤ s) :
    r₂ (z s) = lengthAt f (clock M e z s) ∧
    min (r₁ (z s)) (r₃ (z s)) = separation (f (clock M e z s)) := by
  have ht : clock M e z s ∈ D := hf (mem_Ici.mpr (by
    simpa only [clock_zero] using H.run.increasing.monotone hs))
  have h := H.position ht
  rw [H.run.point] at h
  obtain ⟨ha,hb,hc⟩ := centered_edges M (f (clock M e z s))
  rw [←h,(H.run.valid s).edges.1] at ha
  rw [←h,(H.run.valid s).edges.2.1] at hb
  rw [←h,(H.run.valid s).edges.2.2] at hc
  change _ = ‖rightGap (f _)‖ ∧ _ = min ‖leftGap (f _)‖ ‖(f _).2.2 - (f _).1‖
  rw [←ha,←hb,norm_sub_rev (f _).2.2,←hc,Q_norm,Q_norm,Q_norm]
  exact ⟨rfl,rfl⟩

lemma value (ht : 0 ≤ t) : ∃ s ≥ 0, clock M e z s = t := by
  obtain ⟨s,hs⟩ := H.lives (hf ht)
  refine ⟨s,H.run.increasing.le_iff_le.mp ?_,hs⟩
  rwa [clock_zero,hs]

lemma long (h : ∀ t ≥ 0, lengthAt f t ≤ L) (hs : 0 ≤ s) :
    clock M e z s ≤ L * count M e z s := by
  have hz := increase (p₀ := fun v => L * count M e z v - clock M e z v) hs (by
    intro u hu
    refine ⟨_,((count_deriv H.run u).const_mul L).sub (H.run.clock_deriv u),?_⟩
    have hv : 0 ≤ clock M e z u := by simpa only [clock_zero] using H.run.increasing.monotone hu.1
    rw [factor,(shown_edges H hf hu.1).1]
    apply sub_nonneg.mpr
    have hb := β_pos M e (z u)
    exact mul_le_mul_of_nonneg_right (h _ hv) (by unfold rate r₁ r₃; positivity))
  rw [clock_zero,count_zero,mul_zero,sub_zero] at hz
  exact sub_nonneg.mp hz

lemma covers (hL : 0 < L) (h : ∀ t ≥ 0, lengthAt f t ≤ L) (hs : 0 ≤ s) :
    s ∈ range (count M e z) := by
  obtain ⟨u,hu,he⟩ := value H hf (mul_nonneg hL.le hs)
  have ha := long H hf h hu
  rw [he] at ha
  exact intermediate_value_univ 0 u (count_cont H.run)
    ⟨by rwa [count_zero], le_of_mul_le_mul_left ha hL⟩

end Slow

end Shooting
end Tidal

end ThreeBody.Space
