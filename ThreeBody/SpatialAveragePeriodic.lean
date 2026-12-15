module

public import ThreeBody.SpatialAverageDrift

/-! # A time average for the angular momentum of any escaping bounded pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

variable {X : ℝ → E}

lemma regular_tail (H : Flight M e D f) (h : Outcome D f) :
    ∀ᶠ t in atTop, DifferentiableAt ℝ (BoundedPair.turn f) t :=
  (apart h).mono fun _ ht => (BoundedPair.turn_rate H ht.1 ht.2).differentiableAt

/-- The orbit integral can use any positive period of the comparison motion.
No lower bound on the actual separation of B and C is required. -/
theorem periodic (H : Flight M e D f) (h : Outcome D f) (hx : Repeats f X)
    (hw : 0 < ‖W‖) (hW : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W))
    (hu : Tendsto (BoundedPair.turn f) atTop (𝓝 U))
    (hp : Function.Periodic X T) (ht : 0 < T) :
    Tendsto (fun t => t^2 • (U-BoundedPair.turn f t)) atTop
      (𝓝 ((1/2:ℝ) • meanValue (fun t => leading M W (X t)) T)) := by
  have hg : Continuous (fun t => leading M W (X t)) := (leading_cont M W).comp hx.continuous
  obtain ⟨P,hb,hd⟩ := remove_mean hg (T:=T) (fun t => by rw [hp t]) ht
  exact averaged hu hb (regular_tail H h) (expansion H h hx hw hW) hd

theorem asymptotic (H : MaximalFlight M Q V D f) (h : Outcome D f) :
    ∃ (X : ℝ → E) (W U : E), Repeats f X ∧ 0 < ‖W‖ ∧
      Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W) ∧
      Tendsto (BoundedPair.turn f) atTop (𝓝 U) ∧
      ∀ T > 0, Function.Periodic X T →
        Tendsto (fun t => t^2 • (U-BoundedPair.turn f t)) atTop
          (𝓝 ((1/2:ℝ) • meanValue (fun t => leading M W (X t)) T)) := by
  obtain ⟨⟨_,W,hw,hW⟩,X,hx,_⟩ := (RadialPhase.periodic_iff H).mp h
  obtain ⟨_,U,_,hu,_⟩ := h.limits (Ejection.journey H)
  exact ⟨X,W,U,hx,hw,hW,hu,fun _ ht hp => periodic H.flight h hx hw hW hu hp ht⟩

end Tidal.Average

end ThreeBody.Space
