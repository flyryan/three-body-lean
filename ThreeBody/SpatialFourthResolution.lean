module

public import ThreeBody.SpatialFourthMasses
public import ThreeBody.SpaceFlyoutCoulombImpactOptimalFifteen

/-! # Orders fourteen, fifteen and sixteen inside the two angular ranges -/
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
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


/-- Near alignment, and for every nonperpendicular direction in the
band, order fourteen suffices. Perpendicular contacts with radial
outer velocity need no extra orders either. -/
def Enough (n : ℕ) (M : Masses) (x y d : E) : Prop :=
  14≤n ∧ (⟪x,d⟫≠0 ∨ RadialVector x y ∨ (15≤n ∧ M.m₂≠M.m₃) ∨ 16≤n)

namespace FourthBand
variable (j : FourthBand M P V D f t d)
include j

lemma aligned (k : Sight M (M.energyOf P V) F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V)
    (hr : Enough n M (jacobi M f t) (deriv (jacobi M f) t) d)
    (h : Jet n (inertiaAt M f) t (inertiaAt M g) t) :
    Resolved M D F f g t t := by
  have hk := complete K
  rw [he] at hk
  have a := recordAt H (regular_launch H) j.here
  have b := recordAt K (regular_launch K) k.here
  have mt := (h.mono (show 13 ≤ n from le_trans (by decide : 13 ≤ 14) hr.1)).nine a b
    j.toSite k.toSite
  by_cases hz : ⟪jacobi M f t,d⟫=0
  · rcases hr.2 with hn|ha|⟨hl,hm⟩|hl
    · exact (hn hz).elim
    · have hh := mt.eight.seven.perp_radial j.toSight k hz ha
      exact Or.inl (j.concurrent k (complete H) hk hh)
    · have hh : ¬LastTie M (jacobi M f t) (deriv (jacobi M f) t) d := by
        rintro (⟨hs,_⟩|⟨_,hs,_⟩)
        · exact hm hs
        exact j.not_node hs
      have hp := (h.mono hl).last_picture a b j.toSight k hh
      exact Or.inl (j.concurrent k (complete H) hk (hp.resolve_right (fun h => hm h.1)))
    exact ((h.mono hl).twin a b j.toSight k).resolve (complete H) hk
  exact mt.resolve j.toSight k (complete H) hk hz (fun _ => j.not_node)

end FourthBand

end ThreeBody.Space.Tidal.LongRange.Impact
