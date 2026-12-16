module

public import ThreeBody.SpatialTrialsLimit
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterControls
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownControls
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownExact

/-! # Lower bounds and attainment with no external information -/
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

lemma five (hn : n≤17) (h : Caps n k) : 5≤k :=
  cardinal (Batch.five_records 1 one_pos) (by decide) hn h

lemma three (hn : n≤19) (h : Caps n k) : 3≤k :=
  cardinal (Batch.three_records 1 one_pos) (by decide) hn h

/-- The largest possible minimum list size is attained by a physical
record. No assertion of optimality is made for the numerical bounds. -/
theorem worst (hn : 16≤n) :
    ∃ k, 0<k ∧ k≤120 ∧ (n≤17 → 5≤k) ∧ (n≤19 → 3≤k) ∧ (n≤25 → 2≤k) ∧
      Caps n k ∧ ∃ (t : ℝ) (X : Trial t), X.hit ∧
        ∀ r, Covered X n r ↔ k≤r := by
  obtain ⟨k,hp,hu,hl,t,X,hx,hs,hm⟩ := extremal hn
  have hc : Caps n k := hl.1
  refine ⟨k,hp,hu,fun h => five h hc,fun h => three h hc,fun h => two h hc,
    hc,t,X,hx,fun r => ⟨hm r,?_⟩⟩
  intro he
  obtain ⟨S,h₁,h₂,h₃⟩ := hs
  exact ⟨S,h₁.trans he,h₂,h₃⟩

end Trials
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
