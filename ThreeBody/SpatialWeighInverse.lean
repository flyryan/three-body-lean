module

public import ThreeBody.SpatialWeighSix

/-! # Closed formulas for the three masses from one observation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


/-- Half the second derivative of each squared side minus the squared
relative speed on that side. For zero initial velocities this is length
times the second derivative of length. -/
def corrected (V : Triple3) (f : ℝ → Triple3) :=
  ((Bends f).1-‖a V‖^2,(Bends f).2.1-‖b V‖^2,(Bends f).2.2-‖c V‖^2)

def forceAt (A B C T i : ℝ) := -T*A*cube A+i*impulse A B C

theorem forward (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    corrected V f =
      (forceAt (‖a P‖^2) (‖b P‖^2) (‖c P‖^2) (Sides.total M) (oppositeA M),
       forceAt (‖b P‖^2) (‖c P‖^2) (‖a P‖^2) (Sides.total M) (oppositeB M),
       forceAt (‖c P‖^2) (‖a P‖^2) (‖b P‖^2) (Sides.total M) (oppositeC M)) := by
  let p := observed f
  have h := Sides.dynamics H ho
  change (curvature p.a.s-‖a V‖^2,curvature p.b.s-‖b V‖^2,curvature p.c.s-‖c V‖^2) = _
  dsimp only [p]
  rw [curvature_eq h.first,curvature_eq h.second,curvature_eq h.third,
    force_formula,force_formula,force_formula]
  simp only [forceAt,observed,Sides.record,Edge.row,edge,H.position,H.velocity.deriv,
    add_sub_cancel_left]

def solve (A B C p q r : ℝ) :=
  let u := impulse A B C
  let v := impulse B C A
  let w := impulse C A B
  let x := A*cube A
  let y := B*cube B
  let z := C*cube C
  ((v*w-y*w-z*v)*p+x*w*q+x*v*r) / determinant u v w x y z

lemma denominator (A B C : ℝ) (hs : 0 < area A B C)
    (hu : 0 < weight A B C) :
    determinant (impulse A B C) (impulse B C A) (impulse C A B)
      (A*cube A) (B*cube B) (C*cube C) ≠ 0 := by
  have h := mul_pos hs hu
  rw [weight,←factorization] at h
  exact (mul_ne_zero_iff.mp h.ne').2

theorem inverse {A B C i j k T : ℝ} (hs : 0 < area A B C)
    (hu : 0 < weight A B C) (ht : T = i+j+k) :
    solve A B C (forceAt A B C T i) (forceAt B C A T j) (forceAt C A B T k) = i := by
  unfold solve
  dsimp only
  apply (div_eq_iff (denominator _ _ _ hs hu)).mpr
  rw [ht]
  unfold forceAt determinant
  ring

end ThreeBody.Space.Weighing
