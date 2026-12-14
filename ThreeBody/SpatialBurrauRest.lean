module

public import ThreeBody.SpatialBurrauForever
public import ThreeBody.SpatialTime

/-! # Reflection of the whole orbit from rest -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

lemma rest_center (M : Masses) : M.center (0:Triple3) = 0 := by
  simp [Masses.center]

lemma rest_rewind (h : Start M Q 0 z) : Start M Q 0 (rewind z) := by
  refine ⟨h.motion.past,rewind_clear h.regular,?_,?_⟩
  · rw [rewind,neg_zero,pos_rev,h.positions]
  rw [rewind,neg_zero,vel_rev,h.velocities]
  simp [centered,rest_center]

/-- The maximal flight from rest has an even position curve, with
symmetric domain. This conclusion allows ordinary binary collisions. -/
theorem rest_reflect (hq : Sundman.ordinary Q) (H : MaximalFlight M Q 0 D f)
    (ht : t ∈ D) : -t ∈ D ∧ f (-t) = f t := by
  obtain ⟨z,h⟩ := start M Q 0 hq
  obtain ⟨hh,he⟩ := H.unique (h.maximal hq)
  obtain ⟨hk,hg⟩ := H.unique ((rest_rewind h).maximal hq)
  have hm : -t ∈ D := by
    rw [hh,←lifetime_rewind,←hk]
    exact ht
  refine ⟨hm,?_⟩
  rw [he hm,hg ht,solution,solution,path,path,h.motion.past_positions,rest_center]
  simp

end Burrau

end ThreeBody.Space
