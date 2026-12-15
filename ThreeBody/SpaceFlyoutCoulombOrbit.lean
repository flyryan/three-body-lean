module

public import ThreeBody.SpaceFlyoutCoulombLog

/-! # Two orders of angular momentum for every bounded-pair ejection -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
def meanSpin (M : Masses) (W : E) (X : ℝ → E) (T : ℝ) :=
  primary (fun t => leading M W (X t)) T

def ripple (M : Masses) (W B : E) (X : ℝ → E) (T : ℝ) :=
  secondary (shift M W) (fun t => leading M W (X t)) (fun t => tilted M W B (X t)) T

theorem orbit (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hh : Matched f X) (hw : 0 < ‖W‖) (hb : Offset M f W B)
    (hu : Tendsto (BoundedPair.turn f) atTop (𝓝 U))
    (ht : 0 < T) (hp : Function.Periodic X T) :
    Continuous (ripple M W B X T) ∧ Function.Periodic (ripple M W B X T) T ∧
      Second M W U (meanSpin M W X T) (BoundedPair.turn f) (ripple M W B X T) := by
  have h₀ : Continuous (fun t => leading M W (X t)) := (Average.leading_cont M W).comp hx.continuous
  have h₁ : Continuous (fun t => tilted M W B (X t)) := (tilted_cont M W B).comp hx.continuous
  obtain ⟨hc,hr,Y,ha⟩ := secondary_law (shift M W) h₀ h₁ ht
    (fun t => by rw [hp t]) (fun t => by rw [hp t])
  exact ⟨hc,hr,integrated ha hu (Average.regular_tail H h) (expansion H h hx hh hw hb)⟩

/-- Both regular and radial limiting orbits. The inverse-square coefficient
is constant and the next one is periodic in physical time. -/
theorem universal (H : MaximalFlight M Q V D f) (h : Outcome D f) :
    ∃ X W B U, Repeats f X ∧ 0 < ‖W‖ ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧ Offset M f W B ∧
      Tendsto (BoundedPair.turn f) atTop (𝓝 U) ∧
      ∀ T > 0, Function.Periodic X T →
        Continuous (ripple M W B X T) ∧ Function.Periodic (ripple M W B X T) T ∧
        Second M W U (meanSpin M W X T) (BoundedPair.turn f) (ripple M W B X T) ∧
        Tendsto (fun t => (t/log t) • (t^2 • (BoundedPair.turn f t-U)-meanSpin M W X T))
          atTop (𝓝 ((-2*shift M W) • meanSpin M W X T)) := by
  obtain ⟨_,X,hx,_⟩ := (RadialPhase.periodic_iff H).mp h
  obtain ⟨W,U,hW,hu,hw,_⟩ := h.limits (Ejection.journey H)
  obtain ⟨B,hB,_⟩ := offset H.flight h hx hw hW
  refine ⟨X,W,B,U,hx,hw,hW,hB,hu,?_⟩
  intro T ht hp
  obtain ⟨hc,hr,hs⟩ := orbit H.flight h hx (matching H h hx) hw hB hu ht hp
  exact ⟨hc,hr,hs,hs.logarithm⟩

end Tidal.LongRange

end ThreeBody.Space
