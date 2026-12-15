module

public import ThreeBody.SpatialPassagePositive
public import ThreeBody.SpatialBeyondConserved

/-! # Projecting the conserved angular momentum along the exit ray -/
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
open Beyond (ratio combined)

def initialSpin (M : Masses) (Q V : Triple3) :=
  moment (Flyout.offset M Q) (Flyout.offset M V) + ratio M • spin Q V

lemma combined_value (M : Masses) (hp : HasDerivAt f V t) :
    combined M f t = initialSpin M (f t) V := by
  have hh : deriv (jacobi M f) t = Flyout.offset M V := (Flyout.offset_deriv M hp).deriv
  rw [combined,Beyond.outer,hh,BoundedPair.turn,hp.deriv]
  rfl

lemma conserved_from_launch (H : MaximalFlight M Q V univ f)
    (hd : 0 < r) (ha : ∀ t, Newton.Apart (f t) r) (ht : 0 ≤ t) :
    combined M f t = initialSpin M Q V := by
  have he (u : ℝ) (_ : 0 ≤ u) : HasDerivAt (combined M f) 0 u :=
    Beyond.stationary H.flight (mem_univ u)
      (lt_min (hd.trans_le (ha u).1) (hd.trans_le (ha u).2.2))
  rw [Beyond.same_on_tail he ht,combined_value M H.velocity,H.position]

lemma along_velocity (M : Masses) (P Z : Triple3) :
    ⟪initialSpin M P Z,Flyout.offset M Z⟫ =
      ratio M * ⟪moment (pair P) (pair Z),Flyout.offset M Z⟫ := by
  have ho (x v : E) : ⟪moment x v,v⟫ = 0 := by simp [dot3,moment]; ring
  rw [initialSpin,inner_add_left,real_inner_smul_left,ho,zero_add,spin]

variable {X Y : ℝ → E}

/-- Project the conserved total angular momentum along the limiting escape
velocity. The outer term cancels before passing to the limit. -/
theorem projection (g : Comparison M f X Y W T)
    (hk : ∀ᶠ t in atTop, combined M f t = A) :
    ⟪A,W⟫ = ratio M * ⟪moment (X 0) (Y 0),W⟫ := by
  have hs : Tendsto (fun n : ℕ => n • T) atTop atTop := by
    simp only [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const g.law.duration
  have hx := at_periods (Z:=X) (fun t => (g.law.cycle t).1) g.law.duration g.position
  have hy := at_periods (Z:=Y) (fun t => (g.law.cycle t).2) g.law.duration g.velocity
  have hm := Average.cross_cont.continuousAt.tendsto.comp (hx.prodMk_nhds hy)
  have hw := g.speed.comp hs
  refine tendsto_nhds_unique ((tendsto_const_nhds (x:=A)).inner hw)
    (((hm.inner hw).const_mul (ratio M)).congr' ?_)
  filter_upwards [hs.eventually g.active,hs.eventually hk] with n ht hu
  rw [combined_value M ht] at hu
  exact (along_velocity M (f (n • T)) (deriv f (n • T))).symm.trans
    (congrArg (fun z => ⟪z,Flyout.offset M (deriv f (n • T))⟫) hu)

end Tidal.Passage

end ThreeBody.Space
