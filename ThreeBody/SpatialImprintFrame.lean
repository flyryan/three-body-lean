module

public import ThreeBody.SpatialImprintSingle

/-! # From centered histories to the complete velocities in a fixed frame -/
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
variable {x y d A B w : E} {e h ι : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E}

lemma regular_launch (H : MaximalFlight M P V D f) : Sundman.ordinary P :=
  H.position ▸ regular_start H

lemma move_from_centers
    (he : send O.toLinearIsometry (Space.centered M P)=Space.centered M Q) :
    ∃ x, shiftBy x (send O.toLinearIsometry P) = Q := by
  have ha := congrArg Sides.a he
  have hb := congrArg Sides.b he
  apply Congruence.translated O P Q
  · simpa only [Sides.a,Space.centered,send,Prod.fst_sub,Prod.snd_sub,←map_sub,sub_sub_sub_cancel_right] using! ha
  simpa only [Sides.b,Space.centered,send,Prod.fst_sub,Prod.snd_sub,←map_sub,sub_sub_sub_cancel_right] using! hb

/-- Differentiating at launch recovers the same frame on velocities,
including in the exceptional equilateral case of distance-only measurements. -/
theorem History.frame (hh : History M D F f g)
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g) : Equivalent P V Q W := by
  obtain ⟨O,hO⟩ := hh.2.1
  have hp := hO 0 H.flight.origin
  rw [H.position,K.position] at hp
  have h₁ := Ejection.Frame.three_rate O.toLinearIsometry (centered_deriv M H.velocity)
  have h₂ := centered_deriv M K.velocity
  have hv : send O.toLinearIsometry (Space.centered M V)=Space.centered M W := by
    apply h₁.unique
    apply h₂.congr_of_eventuallyEq
    filter_upwards [H.flight.isOpen.mem_nhds H.flight.origin] with t ht
    exact hO t ht
  obtain ⟨x,hx⟩ := move_from_centers hp
  obtain ⟨y,hy⟩ := move_from_centers hv
  exact ⟨O,x,y,hx,hy⟩

theorem Reconstruction.synced {B : Masses} {v : ℝ → Triple3}
    (h : Reconstruction M B (s • Q) (s • W) D F f v Eq)
    (H : MaximalFlight M P V D f) (hs : Scale s N B) : SameStart M N P V Q W := by
  obtain ⟨U,Z,u,hr,K,hh⟩ := h.history
  obtain ⟨k,hb,hu,hv,_⟩ := hr.permutation
  exact ⟨s,B,k,hs,hb,by rw [hu,hv]; exact hh.frame H K⟩

lemma Reconstruction.same_date
    (h : Reconstruction M N Q W D F f g (fun u v => u=t ∧ v=t)) :
    Reconstruction M N Q W D F f g Eq := by
  obtain ⟨U,Z,u,hr,K,_,_,⟨rfl,rfl⟩,hl⟩ := h
  exact ⟨U,Z,u,hr,K,_,_,rfl,hl⟩

lemma Matches.right {q v : ℝ → ℝ} (h : Matches p s q t) (he : q =ᶠ[𝓝 t] v) :
    Matches p s v t := by
  obtain ⟨z,hl,hr⟩ := h
  exact ⟨z,hl,Imprint.transport hr he⟩

end ThreeBody.Space.Tidal.LongRange.Impact
