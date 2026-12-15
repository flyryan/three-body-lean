module

public import ThreeBody.SpatialPassageRecurrent
public import ThreeBody.SpatialPassageWitness

/-! # Bounded oscillations over a whole interval of speeds -/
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

theorem bounded (g : Comparison M f X Y W T) (i : Side) :
    ∃ B : ℝ, ∀ᶠ t in atTop, rate f i t ≤ B := by
  let r := fun t => model M W (Y t) i
  have hp : Function.Periodic r T := fun t => by dsimp only [r];rw [(g.law.cycle t).2]
  have hy : Continuous Y := continuous_iff_continuousAt.mpr fun t => (g.law.force t).continuousAt
  have hc : Continuous r := by
    dsimp only [r]
    cases i <;> simp only [model] <;> fun_prop
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := (hp.compact_of_continuous g.law.duration.ne' hc).exists_isMaxOn
    (range_nonempty _) continuousOn_id
  refine ⟨r s+1,?_⟩
  filter_upwards [(asymptotic g i).eventually (gt_mem_nhds zero_lt_one)] with t ht
  have hu : r t ≤ r s := hs (mem_range_self t)
  change rate f i t - r t < 1 at ht
  linarith only [ht,hu]

/-- There is one limiting binary period T. In every sufficiently late
interval of length T, each relative speed takes every value from l to h. -/
structure Measured (M : Masses) (r l h : ℝ) (Q V : Triple3) (f : ℝ → Triple3) : Prop
    extends Witness M r Q V f where
  gap : l < h
  repeated : ∃ X Y W T, Comparison M f X Y W T ∧ ∀ᶠ t in atTop, Sweep f l h t T
  variable_speed : ∀ i, ¬ speedLimit f i
  bounded_speed : ∀ i, ∃ B : ℝ, ∀ᶠ t in atTop, rate f i t ≤ B

lemma measured {p : Bounds M} (hr : 0 < r) (he : M.energyOf Q V ≤ e)
    (hw : Witness M r Q V f) (hd : Detection.Hyperbolic M univ f)
    (hf : Reading p (f S) (deriv f S) a b) (hs : Bands M e a b c l h) :
    Measured M r l h Q V f := by
  obtain ⟨X,Y,W,T,g⟩ := comparison hw.maximal hd
  have hE : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ e := by
    filter_upwards with t
    have ho := (hw.clearance t).ordinary hr
    exact ((hw.maximal.flight.laws t (mem_univ t)).regular ho).1.le.trans he
  have hu := envelope hw.maximal (mem_univ S) hf
  have hv := recurrent g hw.newton hE hu hs
  exact ⟨hw,hs.gap,⟨X,Y,W,T,g,hv⟩,fails hs.gap hv,bounded g⟩

end Tidal.Passage

end ThreeBody.Space
