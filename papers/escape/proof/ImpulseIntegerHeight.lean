import ImpulseIntegerFields

/-! Positive heights for every choice of the three positive masses. -/
namespace Three.ImpulseInteger
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable (m : Data)

lemma Bx : B .x seed = ![0,0,4] := by
  funext i
  fin_cases i <;> norm_num [B,seed,normal,vx,qx,dot3]

lemma By : B .y seed = ![-192/25,-144/25,5] := by
  funext i
  fin_cases i <;> norm_num [B,seed,normal,vy,qy,dot3]

lemma Bz : B .z seed = ![-12,0,9] := by
  funext i
  fin_cases i <;> norm_num [B,seed,normal,vz,qz,dot3]

lemma pair (e : Edge) : B e seed ×₃ D (PathForce.A m) e seed ≠ 0 := by
  intro k
  cases e with
  | x =>
    have t := congrFun k 0
    rw [Dx,Bx] at t
    norm_num [cross] at t
    linarith [m.h₃]
  | y =>
    have t := congrFun k 1
    rw [Dy,By] at t
    norm_num [cross] at t
    linarith [m.h₁]
  | z =>
    have t := congrFun k 1
    rw [Dz,Bz] at t
    norm_num [cross] at t
    linarith [m.h₂]

lemma self_pos {v : V ℝ} (h : v ≠ 0) : 0 < v ⋆₃ v :=
  lt_of_le_of_ne (RealPhase.sq_nonneg v) (self_ne h).symm

lemma transverse_pos (e : Edge) :
    0 < D (PathForce.A m) e seed ⋆₃ D (PathForce.A m) e seed := by
  apply self_pos
  intro h
  apply pair m e
  rw [h,cross_zero]

lemma height_pos (e : Edge) : 0 < height (PathForce.A m) e seed := by
  have k := self_pos (pair m e)
  have j := transverse_pos m e
  rw [cross_sq] at k
  rw [height,shift]
  field_simp
  rw [zero_mul]
  exact k

end
end Three.ImpulseInteger
