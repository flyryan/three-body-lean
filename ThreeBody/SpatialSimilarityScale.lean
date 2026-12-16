module

public import ThreeBody.SpatialSimilarityFlight

/-! # Rescale both directions without losing the maximal interval -/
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


namespace Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

lemma initial (hl : 0<l) (H : MaximalFlight M P V D f) :
    motion l f 0=(l^2)⁻¹ • P ∧ HasDerivAt (motion l f) (l • V) 0 :=
  ⟨by rw [motion,mul_zero,H.position],velocity hl (by rw [mul_zero]; exact H.velocity)⟩

/-- The rescaling also takes finite endpoints to finite endpoints, and
preserves the maximal physical interval even at intermediate collisions. -/
theorem maximal (hl : 0<l) (H : MaximalFlight M P V D f) :
    ∃ g, MaximalFlight M ((l^2)⁻¹ • P) (l • V) ((fun u => l^3*u) ⁻¹' D) g ∧
      ∀ u, l^3*u∈D → g u=motion l f u := by
  have ho := (Scale.regular_iff (inv_pos.mpr (pow_pos hl 2)) P).mpr (regular_launch H)
  obtain ⟨F,g,K⟩ := spatial M _ (l • V) ho
  obtain ⟨hf,he⟩ := K.longest _ _ _ (flight hl H.flight)
    (initial hl H).1 (initial hl H).2
  have hl' := inv_pos.mpr hl
  obtain ⟨hp,hv⟩ := initial hl' K
  rw [inv_pow,inv_inv,smul_inv_smul₀ (pow_ne_zero _ hl.ne')] at hp
  rw [inv_smul_smul₀ hl.ne'] at hv
  have hk := (H.longest _ _ _ (flight hl' K.flight) hp hv).1
  have hh : F ⊆ (fun u => l^3*u) ⁻¹' D := by
    intro u hu
    change l^3*u∈D
    apply hk
    simp only [mem_preimage,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hl.ne'),hu]
  exact ⟨g,by rwa [Set.Subset.antisymm hf hh],fun u h => he h⟩

lemma global (hl : 0<l) (H : MaximalFlight M P V univ f) :
    MaximalFlight M ((l^2)⁻¹ • P) (l • V) univ (motion l f) := by
  obtain ⟨g,hg,he⟩ := maximal hl H
  have heq : g=motion l f := funext fun _ => he _ (mem_univ _)
  rwa [heq,preimage_univ] at hg

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
