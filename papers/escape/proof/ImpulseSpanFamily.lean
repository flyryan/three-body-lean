import ImpulseSpanWidth

/-! The line joining the geometries of the two finite-scale tests. -/
namespace Three.ImpulseSpan
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge ImpulseSieve
variable {q v : Point} {e f : Edge} {m : Data} {u : ℝ}

def points (u : ℝ) : Point :=
  pack ![6,0,0] ![3*u-6,4*u,0]

def speeds : Point :=
  pack ![1,1,0] ![-1/2,1/2,3/2]

lemma vx : edgeAt speeds .x = ![1,1,0] := ImpulseGeometry.left _ _
lemma vy : edgeAt speeds .y = ![-1/2,1/2,3/2] := ImpulseGeometry.right _ _

lemma vz : edgeAt speeds .z = ![1/2,3/2,3/2] := by
  rw [at_z,vx,vy]
  funext i; fin_cases i <;> norm_num

lemma axis : pole speeds = ![3/2,-3/2,1] := by
  rw [pole,vx,vy]
  funext i; fin_cases i <;> norm_num [cross]

lemma nonzero : pole speeds ≠ 0 := by
  intro e
  rw [axis] at e
  have j := congrFun e 2
  norm_num at j

lemma speed_values : speed speeds .x = 2 ∧ speed speeds .y = 11/4 ∧ speed speeds .z = 19/4 := by
  norm_num [speed,norm2,vx,vy,vz,dot3]

lemma qx (u : ℝ) : edgeAt (points u) .x = ![6,0,0] := ImpulseGeometry.left _ _
lemma qy (u : ℝ) : edgeAt (points u) .y = ![3*u-6,4*u,0] := ImpulseGeometry.right _ _
lemma qz (u : ℝ) : edgeAt (points u) .z = ![3*u,4*u,0] := by
  rw [at_z,qx,qy]
  funext i; fin_cases i <;> norm_num

lemma areas (u : ℝ) : area (points u) speeds .x = 9 ∧
    area (points u) speeds .y = -(3/2)*(u+6) ∧ area (points u) speeds .z = -(3/2)*u := by
  norm_num [area,axis,qx,qy,qz,dot3] ; constructor <;> ring

lemma skews (u : ℝ) : skew (points u) speeds .x = -6 ∧
    skew (points u) speeds .y = -(11/4)*(7*u-6) ∧ skew (points u) speeds .z = -(73/4)*u := by
  norm_num [skew,axis,qx,qy,qz,vx,vy,vz,cross,dot3] ; constructor <;> ring

lemma separated (hu : 0 < u) (e : Edge) : area (points u) speeds e ≠ 0 := by
  obtain ⟨a,b,c⟩ := areas u
  cases e
  · linarith
  · linarith
  · linarith


lemma decay (h : speed v e < speed v f) (i : 0 < speed v e) :
    invCube v f < invCube v e := by
  have a : 0 < RealPhase.dist v e := Real.sqrt_pos_of_pos i
  have b : RealPhase.dist v e < RealPhase.dist v f := Real.sqrt_lt_sqrt i.le h
  exact pow_lt_pow_left₀ ((inv_lt_inv₀ (a.trans b) a).mpr b)
    (inv_pos.mpr (a.trans b)).le (by decide)

lemma signed (m : Data) : 0 < torque m speeds .x ∧
    torque m speeds .y < 0 ∧ 0 < torque m speeds .z := by
  obtain ⟨x,y,z⟩ := speed_values
  have i : invCube speeds .y < invCube speeds .x := decay (by linarith) (by linarith)
  have j : invCube speeds .z < invCube speeds .y := decay (by linarith) (by linarith)
  exact ⟨mul_pos m.h₃ (sub_pos.mpr j),mul_neg_of_pos_of_neg m.h₁
    (sub_neg.mpr (j.trans i)),mul_pos m.h₂ (sub_pos.mpr i)⟩

lemma torque_ne (m : Data) (e : Edge) : torque m speeds e ≠ 0 := by
  obtain ⟨a,b,c⟩ := signed m
  cases e
  · exact a.ne'
  · exact b.ne
  · exact c.ne'

lemma offsets (m : Data) (hu : 6/7 ≤ u) :
    shift (PathForce.A m) .x (points u,speeds) < 0 ∧
    0 ≤ shift (PathForce.A m) .y (points u,speeds) ∧
    shift (PathForce.A m) .z (points u,speeds) < 0 := by
  obtain ⟨a,b,c⟩ := signed m
  obtain ⟨i,j,k⟩ := skews u
  have hn : 0 < norm2 (pole speeds) :=
    lt_of_le_of_ne (RealPhase.sq_nonneg _) (self_ne nonzero).symm
  rw [offset nonzero a.ne',offset nonzero b.ne,offset nonzero c.ne',i,j,k]
  refine ⟨div_neg_of_neg_of_pos (by norm_num) (mul_pos a hn),?_,
    div_neg_of_neg_of_pos (by linarith) (mul_pos c hn)⟩
  exact div_nonneg_of_nonpos (by linarith) (mul_neg_of_neg_of_pos b hn).le

end
end Three.ImpulseSpan
