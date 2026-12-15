module

public import ThreeBody.SpatialPassageNecessary

/-! # The two long sides of a linear escape -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
variable {X Y : ℝ → E}

theorem lengths (hx : Repeats f X) (hw : 0 < ‖W‖)
    (hy : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)) : LinearPair f := by
  obtain ⟨hb,hc⟩ := Average.scaled_vectors hx hy
  have ib : Tendsto (fun t => t⁻¹ • sideB (f t)) atTop (𝓝 W) := by
    simpa only [sideB,← smul_neg,neg_sub,neg_neg] using! hb.neg
  have ic : Tendsto (fun t => t⁻¹ • sideC (f t)) atTop (𝓝 W) := by
    simpa only [sideC,← smul_neg,neg_sub,neg_neg] using! hc.neg
  exact ⟨hx.bounded,‖W‖,hw,(grow (S:=sideB) ib hw).1,(grow (S:=sideC) ic hw).1⟩

theorem on_escape (H : MaximalFlight M Q V D f) (h : Outcome D f) : LinearPair f := by
  obtain ⟨⟨_,_,hw,hy⟩,_,hx,_⟩ := (RadialPhase.periodic_iff H).mp h
  exact lengths hx hw hy

theorem regular_lengths (g : Comparison M f X Y W T) : LinearPair f := by
  have hr : Repeats f X :=
    ⟨continuous_iff_continuousAt.mpr (fun t => (g.law.velocity t).continuousAt),
      ⟨T,g.law.duration,fun t => (g.law.cycle t).1⟩,g.position⟩
  exact lengths hr g.leaving (RadialPhase.limiting_ray (x:=jacobi M f)
    (g.active.mono fun _ ht => Flyout.offset_deriv M ht) g.speed)

lemma far_sides (h : LinearPair f) : Individual.far f .AB ∧ Individual.far f .AC := by
  obtain ⟨_,v,hv,hb,hc⟩ := h
  have aux (i : Side) (h' : Tendsto (fun t => distance f i t/t) atTop (𝓝 v)) :
      Individual.far f i := by
    apply (h'.pos_mul_atTop hv tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_mul_cancel₀ _ ht.ne'
  exact ⟨aux _ hb,aux _ hc⟩

end Tidal.Passage

end ThreeBody.Space
