module

public import ThreeBody.SpatialKickFutures

/-! # Only the central launch has infinitely many collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- In every velocity neighborhood an entire one-dimensional family
has the same initial positions, masses, momentum, energy and angular
momentum. All its members have an escaping A and a confined BC pair.
Exactly the central member has infinitely many future collisions. -/
def Arc (M : Masses) (Q V : Triple3) :=
  ∃ W : ℝ → Triple3, Continuous W ∧ Function.Injective W ∧ W 0 = V ∧
    (∀ t, Same M Q V (W t)) ∧ (∀ t ≠ 0, spin Q (W t) ≠ 0) ∧
    ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ t : ℝ, |t| < r →
      dist (W t) V < ε ∧ Ready M Q (W t) ∧ Fate M Q (W t) (t = 0)

theorem arc (ho : Sundman.ordinary Q) (h : Ready M Q V) (hi : RepeatTest M Q V) :
    Arc M Q V := by
  have hx : pair Q ≠ 0 := ((ordinary_edges _).mp ho).2.1
  obtain ⟨g⟩ := directions M hx h.radial
  refine ⟨g.launch,g.continuous,g.injective,g.original,g.same,
    fun _ => g.crossed hi.1,fun ε hε => ?_⟩
  have ht := g.continuous.tendsto 0
  rw [g.original] at ht
  obtain ⟨r,hr,hsub⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually (Metric.ball_mem_nhds V hε)).and (g.ready h))
  refine ⟨r,hr,fun t hu => ?_⟩
  obtain ⟨hc,hh⟩ := hsub (show dist t 0 < r by rwa [Real.dist_eq,sub_zero])
  exact ⟨hc,hh,changes ho hi g hh⟩

theorem nearby_finite (ho : Sundman.ordinary Q) (h : Ready M Q V) (hi : RepeatTest M Q V)
    (hε : 0 < ε) :
    ∃ Z D f, dist Z V < ε ∧ Z ≠ V ∧ Same M Q V Z ∧ spin Q Z ≠ 0 ∧
      MaximalFlight M Q Z D f ∧ Ici 0 ⊆ D ∧ Outcome D f ∧ (LongRange.shocks f).Finite := by
  obtain ⟨W,_,hinj,hzero,hsame,hspin,hsmall⟩ := arc ho h hi
  obtain ⟨r,hr,h⟩ := hsmall ε hε
  have hp : 0 < r/2 := by linarith only [hr]
  obtain ⟨hδ,_,⟨D,f,H⟩,hF⟩ := h (r/2) (by rw [abs_of_pos hp]; linarith only [hr])
  obtain ⟨hd,hb,hc⟩ := hF D f H
  exact ⟨_,D,f,hδ,fun e => hp.ne' (hinj (e.trans hzero.symm)),hsame _,hspin _ hp.ne',
    H,hd,hb,not_infinite.mp (mt hc.mp hp.ne')⟩

end Tidal.Retune

end ThreeBody.Space
