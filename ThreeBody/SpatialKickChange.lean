module

public import ThreeBody.SpaceFlyoutCoulombVerdict
public import ThreeBody.SpaceFlyoutSlopeTotal

/-! # Independent control of the two relative velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- Add prescribed changes of the two relative velocities without
altering the velocity of the common center of mass. -/
def shift (M : Masses) (V : Triple3) (a b : E) : Triple3 :=
  V + centered M (b+Flyout.right M • a,0,a)

lemma shift_pair (M : Masses) (V : Triple3) (a b : E) :
    pair (shift M V a b) = pair V + a := by
  simp only [pair,shift,centered,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  abel

lemma shift_outer (M : Masses) (V : Triple3) (a b : E) :
    Flyout.offset M (shift M V a b) = Flyout.offset M V + b := by
  rw [Flyout.offset,shift_pair,Flyout.offset]
  simp only [shift,centered,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_add]
  abel

lemma shift_center (M : Masses) (V : Triple3) (a b : E) :
    M.center (shift M V a b) = M.center V := by
  let T : Triple3 := (b+Flyout.right M • a,0,a)
  have h : M.center (V+centered M T) = M.center V + M.center (centered M T) := by
    simp only [Masses.center,Prod.fst_add,Prod.snd_add,smul_add]
    abel
  exact h.trans (by rw [center_zero,add_zero])

lemma shift_zero (M : Masses) (V : Triple3) : shift M V 0 0 = V := by
  simp [shift,centered,Masses.center]

lemma shift_cont (M : Masses) (V : Triple3) :
    Continuous (fun s : E × E => shift M V s.1 s.2) := by
  unfold shift centered Masses.center
  fun_prop

end Tidal.Retune

end ThreeBody.Space
