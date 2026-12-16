module

public import ThreeBody.SpatialWeighForces

/-! # Lengths, relative speed norms and the second derivatives of squared distances -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


/-- Three strict triangle inequalities in measured lengths. -/
def Strict (P : Triple3) :=
  ‖a P‖ < ‖b P‖ + ‖c P‖ ∧ ‖b P‖ < ‖c P‖ + ‖a P‖ ∧ ‖c P‖ < ‖a P‖ + ‖b P‖

def Bends (f : ℝ → Triple3) :=
  (curvature (fun t => ‖a (f t)‖^2),curvature (fun t => ‖b (f t)‖^2),
    curvature (fun t => ‖c (f t)‖^2))

def Parameters (M : Masses) := (M.G*M.m₁,M.G*M.m₂,M.G*M.m₃)

lemma Strict.ordinary (hs : Strict P) : Sundman.ordinary P := by
  rw [ordinary_edges]
  change a P ≠ 0 ∧ b P ≠ 0 ∧ c P ≠ 0
  obtain ⟨ha,hb,hc⟩ := hs
  refine ⟨norm_pos_iff.mp ?_,norm_pos_iff.mp ?_,norm_pos_iff.mp ?_⟩ <;> linarith

lemma Strict.area_pos (hs : Strict P) :
    0 < area (‖a P‖^2) (‖b P‖^2) (‖c P‖^2) := by
  have id (x y z : ℝ) : area (x^2) (y^2) (z^2) =
      (x+y+z)*(y+z-x)*(z+x-y)*(x+y-z) := by unfold area; ring
  rw [id]
  obtain ⟨ha,hb,hc⟩ := hs
  exact mul_pos (mul_pos (mul_pos (by linarith [norm_nonneg (a P)]) (sub_pos.mpr ha))
    (sub_pos.mpr hb)) (sub_pos.mpr hc)

lemma scaled_sum (M : Masses) :
    Sides.total M = oppositeA M + oppositeB M + oppositeC M := by
  unfold Sides.total oppositeA oppositeB oppositeC Masses.total
  ring

lemma slide (H : MaximalFlight M P V D f) :
    sizeA (observed f) = ‖a P‖^2 ∧ sizeB (observed f) = ‖b P‖^2 ∧
    sizeC (observed f) = ‖c P‖^2 := by
  simp only [sizeA,sizeB,sizeC,observed,Sides.record,Edge.row,edge,H.position,and_self]

lemma same_lengths (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hr : distances P = distances Q) (hc : Bends f = Bends g) :
    Readings (observed f) (observed g) := by
  change (‖a P‖,‖b P‖,‖c P‖) = (‖a Q‖,‖b Q‖,‖c Q‖) at hr
  simp only [Prod.mk.injEq] at hr
  simp only [Bends,Prod.mk.injEq] at hc
  refine ⟨⟨?_,hc.1⟩,⟨?_,hc.2.1⟩,?_,hc.2.2⟩ <;>
    simp only [observed,Sides.record,Edge.row,edge,H.position,K.position,hr.1,hr.2.1,hr.2.2]

lemma same_speeds (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hv : distances V = distances W) : EqualSpeeds (observed f) (observed g) := by
  change (‖a V‖,‖b V‖,‖c V‖) = (‖a W‖,‖b W‖,‖c W‖) at hv
  simp only [Prod.mk.injEq] at hv
  simp only [EqualSpeeds,observed,Sides.record,Edge.row,edge,H.velocity.deriv,K.velocity.deriv,
    hv.1,hv.2.1,hv.2.2,and_self]

end ThreeBody.Space.Weighing
