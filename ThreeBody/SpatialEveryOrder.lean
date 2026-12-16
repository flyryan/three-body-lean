module

public import ThreeBody.SpatialEveryFrame

/-! # Removing the choice of the colliding pair -/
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

namespace Naming

/-- Pull a permutation of the cyclically reordered bodies back to
the original order. -/
def back : Naming → Naming
  | .abc => .abc
  | .bca => .bca
  | .cab => .cab
  | .acb => .cba
  | .bac => .acb
  | .cba => .bac

lemma back_body (k : Naming) (M : Masses) :
    k.back.body M=masses (masses (k.body (masses M))) := by cases k <;> rfl

lemma back_apply (k : Naming) (Q : Triple3) :
    k.back.apply Q=labels (labels (k.apply (labels Q))) := by cases k <;> rfl

end Naming

lemma FixedStart.back (h : FixedStart (masses M) (labels P) (labels V) (labels Q) (labels W)) :
    FixedStart M P V Q W := by
  obtain ⟨k,hk,O,x,y,hx,hy⟩ := h
  refine ⟨k.back,?_,O,x,y,?_,?_⟩
  · rw [Naming.back_body,hk]
    rfl
  · rw [Naming.back_apply,←hx]
    rfl
  rw [Naming.back_apply,←hy]
  rfl

local notation "rot" => Ejection.Cycle.next

/-- This predicate refers to the scalar chart at a single common date,
so both triples can be relabeled together without changing the data. -/
def Tested (n : ℕ) (M : Masses) (P V Q W : Triple3) (D F : Set ℝ)
    (f g : ℝ → Triple3) (t : ℝ) : Prop :=
  MaximalFlight M P V D f ∧ MaximalFlight M Q W F g ∧ M.energyOf Q W=M.energyOf P V ∧
  t∈D ∩ F ∧ Jet n (inertiaAt M f) t (inertiaAt M g) t

lemma Tested.cycle (a : Tested n M P V Q W D F f g t) :
    Tested n (masses M) (labels P) (labels V) (labels Q) (labels W)
      D F (rot f) (rot g) t := by
  obtain ⟨H,K,he,ht,h⟩ := a
  have hi (u : ℝ → Triple3) : inertiaAt (masses M) (rot u)=inertiaAt M u :=
    funext fun _ => Ejection.Cycle.spread _ _
  exact ⟨cycle_maximal H,cycle_maximal K,by rw [Ejection.Cycle.energy,Ejection.Cycle.energy,he],
    ht,by rw [hi,hi];exact h⟩

lemma Tested.known (a : Tested 16 M P V Q W D F f g t) (hb : (f t).2.1=(f t).2.2) :
    FixedStart M P V Q W := by
  obtain ⟨H,K,he,⟨ht,hu⟩,h⟩ := a
  exact history_start H (from_sixteen H K (regular_launch H) (regular_launch K)
    he ht hu (collision_gap hb) h)

/-- No information about the identities of the two colliding bodies
is required on either side. -/
theorem Tested.any_pair (a : Tested 16 M P V Q W D F f g t) (hb : ¬Sundman.ordinary (f t)) :
    FixedStart M P V Q W := by
  obtain ⟨_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩ := (hit_iff (M:=M)).mp hb
  · exact a.known h
  · exact (a.cycle.known h).back
  exact (a.cycle.cycle.known h).back.back

end ThreeBody.Space.Tidal.LongRange.Impact
