module

public import ThreeBody.SpatialSightProjection

/-! # Stationary values of the projected Kepler velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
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

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
variable (g : Comparison M f X Y W T)
include g

lemma along (p : E) (t : ℝ) :
    HasDerivAt (fun s => ⟪p,X s⟫) ⟪p,Y t⟫ t := by
  simpa only [inner_zero_left,add_zero] using
    (hasDerivAt_const t p).inner ℝ (g.law.velocity t)

lemma curvature (p : E) (t : ℝ) :
    HasDerivAt (fun s => ⟪p,Y s⟫) (-gm M * ((‖X t‖^3)⁻¹*⟪p,X t⟫)) t := by
  simpa only [inner_zero_left,add_zero,pull,real_inner_smul_right] using
    (hasDerivAt_const t p).inner ℝ (g.law.force t)

lemma stationary (he : IsLocalExtr (fun s => ⟪p,Y s⟫) t) : ⟪p,X t⟫ = 0 := by
  have h := (curvature g p t).deriv.symm.trans he.deriv_eq_zero
  have hk := gm_pos M
  have hr := g.law.clear t
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (neg_ne_zero.mpr hk.ne'))).resolve_left (by positivity)

lemma constant_projection (h : ∀ t, ⟪p,Y t⟫ = c) : moment p (moment (X 0) (Y 0)) = 0 := by
  have hh (t) : ⟪p,X t⟫ = 0 := by
    apply stationary g
    left
    filter_upwards with u
    change ⟪p,Y t⟫ ≤ ⟪p,Y u⟫
    rw [h,h]
  have hd := along g p 0
  simp only [hh] at hd
  have he := hd.unique (hasDerivAt_const 0 (0:ℝ))
  rw [Passage.triple,hh,he,zero_smul,zero_smul,sub_zero]

lemma crosses_zero (p : E) : ∃ t, ⟪p,Y t⟫ = 0 := by
  have hp : Function.Periodic (fun t => ⟪p,X t⟫) T := fun t => by
    dsimp only
    rw [(g.law.cycle t).1]
  have hc := continuous_iff_continuousAt.mpr (fun t => (along g p t).continuousAt)
  obtain ⟨_,⟨t,rfl⟩,hs⟩ := (hp.compact_of_continuous g.law.duration.ne' hc).exists_isMaxOn
    (range_nonempty _) continuousOn_id
  have he : IsLocalMax (fun t => ⟪p,X t⟫) t :=
    Eventually.of_forall fun u => hs (mem_range_self u)
  exact ⟨t,(along g p t).deriv.symm.trans he.deriv_eq_zero⟩

end Tidal.Sight

end ThreeBody.Space
