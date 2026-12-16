module

public import ThreeBody.SpatialTrialsCaps

/-! # A list consisting of a single orbit would also identify the complete size history -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Trials

open Counts Program.ProofBox.Cluster
variable {m k q : ℕ} {X : Trial t}

lemma Caps.controls (h : Caps n k) (hk : k≤1) : Controls n := by
  obtain ⟨m,hm⟩ := Lift.bound
  intro t X Y hx
  refine ⟨fun hxy => ?_,fun hg => (chart_record hg X.valid X.inside n).2⟩
  obtain ⟨S,hs,_,hc⟩ := h X hx
  obtain ⟨A,ha,he⟩ := hc X (X.refl n)
  obtain ⟨B,hb,hg⟩ := hc Y hxy
  have heq := Finset.card_le_one_iff.mp (hs.trans hk) ha hb
  subst B
  exact (hm X Y hx).mp ((he.all_orders m).symm.trans (hg.all_orders m))

lemma two (hn : n≤25) (h : Caps n k) : 2≤k := by
  by_contra! he
  have := Hidden.lower (h.controls (by omega))
  omega

end Trials
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
