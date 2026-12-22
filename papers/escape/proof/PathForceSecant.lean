import PathForceForce

/-! A division by a vanishing time coordinate, expressed with only regular denominators. -/
namespace Three.PathForce
noncomputable section
open RealPhase Filter Topology
variable {X : Type} [TopologicalSpace X] {x y : Band X} {r : C(X,ℝ)}

def shiftSq (x y : Band X) (r : C(X,ℝ)) (e : Edge) :=
  (side (move x y r) e + side x e) ⋆₃ side y e

def radial (x y : Band X) (r : C(X,ℝ)) (e : Edge) :=
  shiftSq x y r e * Ring.inverse (radius (move x y r) e + radius x e)

def shiftInv (x y : Band X) (r : C(X,ℝ)) (e : Edge) :=
  -radial x y r e * invrad x e * invrad (move x y r) e

def shiftCube (x y : Band X) (r : C(X,ℝ)) (e : Edge) :=
  shiftInv x y r e * (invrad (move x y r) e ^ 2 +
    invrad (move x y r) e * invrad x e + invrad x e ^ 2)

def shiftFrac (x y : Band X) (r : C(X,ℝ)) (e : Edge) : Band X := fun i =>
  invrad (move x y r) e ^ 3 * side y e (axis i) + shiftCube x y r e * side x e (axis i)

def secant (m : Data) (x y : Band X) (r : C(X,ℝ)) := together m (shiftFrac x y r)

theorem side_move (x y : Band X) (r : C(X,ℝ)) (e : Edge) (i : Fin 3) :
    side (move x y r) e i = side x e i + r * side y e i := by
  cases e <;> simp only [side, move]; ring

theorem rad_sq (x : Band X) (e : Edge) : radius x e ^ 2 = lengthSq x e := by
  ext s
  rw [sq, ContinuousMap.mul_apply, radius_value, dist_sq, square_at, sq_value]

theorem sq_shift (x y : Band X) (r : C(X,ℝ)) (e : Edge) :
    lengthSq (move x y r) e - lengthSq x e = r * shiftSq x y r e := by
  simp only [lengthSq, shiftSq, dot3, Pi.add_apply, side_move]
  ring

theorem radius_shift (a : Safe x) (b : Safe (move x y r)) (e : Edge) :
    radius (move x y r) e - radius x e = r * radial x y r e := by
  have i := Ring.mul_inverse_cancel _ ((ContinuousMap.isUnit_iff_forall_ne_zero
    (radius (move x y r) e + radius x e)).mpr (fun s =>
      (add_pos (rad_pos b e s) (rad_pos a e s)).ne'))
  rw [radial, ←mul_assoc, ←sq_shift, ←rad_sq, ←rad_sq, sq_sub_sq, mul_comm
    (radius (move x y r) e + radius x e), mul_assoc, i, mul_one]

theorem inverse_shift (a : Safe x) (b : Safe (move x y r)) (e : Edge) :
    invrad (move x y r) e - invrad x e = r * shiftInv x y r e := by
  let u := move x y r
  calc
    _ = radius x e * invrad x e * invrad u e -
        radius u e * invrad u e * invrad x e := by
      rw [rad_inv a, rad_inv b, one_mul, one_mul]
    _ = -(radius u e - radius x e) * invrad x e * invrad u e := by ring
    _ = _ := by rw [radius_shift a b, shiftInv]; unfold u; ring

theorem cube_shift (a : Safe x) (b : Safe (move x y r)) (e : Edge) :
    invrad (move x y r) e ^ 3 - invrad x e ^ 3 = r * shiftCube x y r e := by
  rw [shiftCube, ←mul_assoc, ←inverse_shift a b]
  ring

theorem frac_shift (a : Safe x) (b : Safe (move x y r)) (e : Edge) (i : Idx) :
    frac (move x y r) e i = frac x e i + r * shiftFrac x y r e i := by
  simp only [frac, side_move, shiftFrac]
  linear_combination side x e (axis i) * cube_shift a b e

theorem identity (m : Data) (a : Safe x) (b : Safe (move x y r)) :
    force m (move x y r) = move (force m x) (secant m x y r) r := by
  funext i
  ext s
  simp only [force, together, frac_shift a b]
  simp only [secant, together, move, ContinuousMap.neg_apply,
    ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply, smul_eq_mul]
  ring

end
end Three.PathForce
