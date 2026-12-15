module

public import ThreeBody.SpatialPassageList
public import ThreeBody.SpatialAverageSmall

/-! # Collision-free escape outside a literal list using mutual speeds -/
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
open Shooting.Inclined (total pole volume)
open Shooting (planar)

lemma from_exact (h : Average.Exact M e a Q V D f) :
    ∃ C d W, Approach M f 2 C d W := by
  obtain ⟨z,_⟩ := RadialPhase.make_clock (Ejection.journey h.motion) (Average.outcome h.toApproach) h.zero
  obtain ⟨d,hd,hz,_⟩ := z.direction
  obtain ⟨l,θ,W,u,hl,hw,_,ho,hW,_,_,ha⟩ := h.limit
  have hc := (Average.nonzero M (div_pos (gm_pos M) (sq_pos_of_pos hl)) hw).mpr ho
  exact ⟨_,d,W,⟨z⟩,by decide,hc,ha.spin,hd,hz.limit (by decide),hW,hw⟩

/-- A conclusion in physical coordinates. Both long distances divided
by time tend to the same strictly positive number. The speed of every
pair exceeds any prescribed bound at the same arbitrarily late times. -/
structure Escape (M : Masses) (e a : ℝ) (Q V : Triple3) (D : Set ℝ)
    (f : ℝ → Triple3) : Prop extends Average.Exact M e a Q V D f where
  lengths : LinearPair f
  jacobi : ∃ W : E, 0 < ‖W‖ ∧ Tendsto (deriv (Ejection.jacobi M f)) atTop (𝓝 W)
  visits : ∀ T K : ℝ, ∃ t > T, IsLocalMin (lengthAt f) t ∧
    Sundman.ordinary (f t) ∧ ∀ i, K < rate f i t
  failure : ∀ i : Side, ∀ c : ℝ, ¬ Tendsto (rate f i) atTop (𝓝 c)
  omitted : ¬Individual.Listed f

theorem realized (h : Average.Exact M e a Q V D f) : Escape M e a Q V D f := by
  obtain ⟨C,d,W,g⟩ := from_exact h
  obtain ⟨hl,hn⟩ := distance_and_speed g
  exact ⟨h,hl,⟨W,g.leaving,g.velocity⟩,simultaneous g,no_limit g,hn⟩

theorem planar_escape (M : Masses) (e j a : ℝ) :
    ∃ Q V D f, Escape M e a Q V D f ∧
      0 < moment (pair Q) (Flyout.offset M Q) 2 ∧
      total M Q V = j • pole ∧ ∀ t ≥ 0, planar (f t) ∧ planar (deriv f t) ∧
        total M (f t) (deriv f t) = j • pole := by
  obtain ⟨Q,V,D,f,h,hs⟩ := Average.plane M e j a
  exact ⟨Q,V,D,f,realized h,hs⟩

theorem spatial_escape (M : Masses) (e a : ℝ) (hj : 0 < b) :
    ∃ Q V f, Escape M e a Q V univ f ∧ 0 < volume M Q V ∧ ‖total M Q V‖ = b := by
  obtain ⟨Q,V,f,h,hv,hb,_⟩ := Average.levels M e a hj
  exact ⟨Q,V,f,realized h,hv,hb⟩

end Tidal.Passage

end ThreeBody.Space
