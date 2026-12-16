module

public import ThreeBody.SpatialSignalInputs

/-! # The observable and all accelerations belong to the algebra -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace

lemma positions_ab : Vec (fun z => ab z.Q) := Vec.qB.sub Vec.qA
lemma positions_bc : Vec (fun z => bc z.Q) := Vec.qC.sub Vec.qB
lemma positions_ac : Vec (fun z => ac z.Q) := Vec.qC.sub Vec.qA

lemma signal : Poly (fun z => z.M.spread z.Q) := by
  simp only [Masses.spread,Masses.relative,div_eq_mul_inv]
  exact ((((Poly.m₁.mul Poly.m₂).mul Poly.scale).mul
      (positions_ab.dot positions_ab)).add (((Poly.m₂.mul Poly.m₃).mul Poly.scale).mul
      (positions_bc.dot positions_bc))).add (((Poly.m₁.mul Poly.m₃).mul Poly.scale).mul
      (positions_ac.dot positions_ac))

lemma forceA : Vec (fun z => (z.M.accel z.Q).1) :=
  Vec.scale Poly.grav ((Vec.scale Poly.m₂ (positions_ab.force Poly.invAB)).add
    (Vec.scale Poly.m₃ (positions_ac.force Poly.invAC)))

lemma forceB : Vec (fun z => (z.M.accel z.Q).2.1) :=
  Vec.scale Poly.grav ((Vec.scale Poly.m₃ (positions_bc.force Poly.invBC)).sub
    (Vec.scale Poly.m₁ (positions_ab.force Poly.invAB)))

lemma forceC : Vec (fun z => (z.M.accel z.Q).2.2) :=
  Vec.scale Poly.grav ((Vec.scale Poly.m₁ (positions_ac.force Poly.invAC)).neg.sub
    (Vec.scale Poly.m₂ (positions_bc.force Poly.invBC)))

end ThreeBody.Space.Signal
