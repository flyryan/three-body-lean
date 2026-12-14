module

public import ThreeBody.SpatialBurrauTrack

/-! # Velocity reversal for moving initial triangles -/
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

lemma flip_energy (M : Masses) (Q V : Triple3) :
    M.energyOf Q (-V) = M.energyOf Q V := by
  simp only [Masses.energyOf,Masses.spread,Masses.relative,Prod.fst_neg,Prod.snd_neg,
    neg_sub_neg,real_inner_self_eq_norm_sq]
  simp only [norm_sub_rev V.1 V.2.1,norm_sub_rev V.2.1 V.2.2,norm_sub_rev V.1 V.2.2]

lemma flip_center (M : Masses) (V : Triple3) : M.center (-V) = -M.center V := by
  simp only [Masses.center,Prod.fst_neg,Prod.snd_neg]
  module

lemma flip_start (h : Start M Q V z) : Start M Q (-V) (rewind z) := by
  refine ⟨by rw [flip_energy];exact h.motion.past,rewind_clear h.regular,?_,?_⟩
  · rw [rewind,neg_zero,pos_rev,h.positions]
  rw [rewind,neg_zero,vel_rev,h.velocities]
  simp only [centered,flip_center,←Prod.neg_mk,neg_sub_neg,neg_sub]

/-- Reversing the initial velocities suffices to control negative times.
This includes starts with nonzero velocity of the center of mass. -/
theorem flip_future (hq : Sundman.ordinary Q) (H : MaximalFlight M Q V D f)
    {D' : Set ℝ} (G : MaximalFlight M Q (-V) D' g) (ht : t ∈ D') :
    -t ∈ D ∧ f (-t) = g t := by
  obtain ⟨z,h⟩ := start M Q V hq
  obtain ⟨hh,he⟩ := H.unique (h.maximal hq)
  obtain ⟨hk,hg⟩ := G.unique ((flip_start h).maximal hq)
  have hm : -t ∈ D := by
    rw [hh,←lifetime_rewind]
    rwa [hk,flip_energy] at ht
  refine ⟨hm,?_⟩
  rw [he hm,hg ht,solution,solution,flip_energy,path,path,h.motion.past_positions,
    flip_center,smul_neg,neg_smul]

end Burrau

end ThreeBody.Space
