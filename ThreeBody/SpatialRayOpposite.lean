module

public import ThreeBody.SpatialRayRead

/-! # Two first collisions with identical first seven readings -/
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
open Flyout (left right innerMass)
open BoundedPair (binding)
open Burrau (pair)
open Ejection.Line (pt)

namespace Fork

lemma even_part (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (y : E) (hd : ‖d‖=1) :
    seven M e x y d = seven M e x y (-d) := by
  have ht : tide M x d=tide M x (-d) := by
    rw [tide_eq hx hd,tide_eq hx (by rw [norm_neg,hd] : ‖-d‖=1),inner_neg_right,neg_sq]
  rw [seven,seven,ht]

lemma no_eighth (j : Sight M e D f t d) (k : Sight M e F g t (-d))
    (hm : M.m₂≠M.m₃) (hs : jacobi M f t=jacobi M g t)
    (hz : ⟪jacobi M f t,d⟫≠0) (hn : ¬Nodal (jacobi M f t) d) :
    ¬Eight (inertiaAt M f) t (inertiaAt M g) t := by
  intro h
  have he := h.projection j k hm hn
  rw [←hs,inner_neg_right] at he
  exact hz (by linarith only [he])

/-- Same named masses, gravitational constant, energy and first collision
time. The two sign choices are realized by ordinary launches and are
inequivalent even under a change of frame, labels and scale. -/
theorem ambiguity (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (y : E) (hd : ‖d‖=1)
    (hm : M.m₂≠M.m₃) (hz : ⟪x,d⟫≠0) (hn : ¬Nodal x d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
      MaximalFlight M P V D f ∧ MaximalFlight M Q W F g ∧
      M.energyOf P V=e ∧ M.energyOf Q W=e ∧
      Sight M e D f t d ∧ Sight M e F g t (-d) ∧
      (∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u)) ∧
      (∀ u ∈ Ico 0 t, u∈F ∧ Sundman.ordinary (g u)) ∧
      Matches (inertiaAt M f) t (inertiaAt M g) t ∧
      ¬Eight (inertiaAt M f) t (inertiaAt M g) t ∧
      ¬Signal.SameRecord M M D F f g ∧ ¬SameOrbit M M P V Q W D F f g := by
  filter_upwards [first_reading M e hx y hd,
    first_reading M e hx y (show ‖-d‖=1 by rw [norm_neg,hd])] with t h₁ h₂
  obtain ⟨P,V,D,f,H,he,j,hj,_,ha,hl⟩ := h₁
  obtain ⟨Q,W,F,g,K,he',k,hk,_,hb,hr⟩ := h₂
  have h₈ := no_eighth j k hm (hj.trans hk.symm) (by rwa [hj]) (by rwa [hj])
  have h₇ : Matches (inertiaAt M f) t (inertiaAt M g) t := by
    refine ⟨_,ha.seven,?_⟩
    rw [even_part M e hx y hd]
    exact hb.seven
  have hc : ¬Signal.SameRecord M M D F f g := fun h =>
    h₈ (j.eight_germ (local_record H h j.here).2)
  exact ⟨P,V,Q,W,D,F,f,g,H,K,he,he',j,k,hl,hr,h₇,h₈,hc,
    fun h => hc (h.start.record H K (regular_launch H) (regular_launch K))⟩

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
