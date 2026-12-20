import PathForceNewton

/-! Physical transformations preserving centered data, angular momentum and energy equations. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {m : Data} {p v : Triple} {r : Snapshot} {a b t : ℝ}

def times3 (a : ℝ) (p : Triple) : Triple := ⟨a • p.a,a • p.b,a • p.c⟩

def radial (t : ℝ) (p v : Triple) : Triple :=
  ⟨v.a + t • p.a,v.b + t • p.b,v.c + t • p.c⟩

@[simp] theorem unit3 (p : Triple) : times3 1 p = p :=
  by simp [times3]

@[simp] theorem radial_zero (p v : Triple) : radial 0 p v = v :=
  by simp [radial]

theorem twice (a b : ℝ) (p : Triple) :
    times3 a (times3 b p) = times3 (a*b) p := by simp [times3,mul_smul]

theorem pair_scale (a : ℝ) (p : Triple) : (times3 a p).pair = a • p.pair := by
  funext i
  rw [Triple.pair,Triple.pair]
  simp only [times3,←smul_sub]
  cases i <;> rfl

theorem pair_add (t : ℝ) (p v : Triple) : (radial t p v).pair = v.pair + t • p.pair := by
  have f (x y z w : V ℝ) : (x+t • z)-(y+t • w)=x-y+t • (z-w) := by
    rw [smul_sub]
    abel
  funext i
  simp only [Triple.pair,radial,f]
  cases i <;> rfl

theorem apart (hp : p.apart) (ha : 0 < a) : (times3 a p).apart := by
  rw [←Triple.admissible,pair_scale]
  exact PathForce.apart_smul ha.ne' (p.admissible.mpr hp)

theorem center (hp : m.Centered p) (a : ℝ) : m.Centered (times3 a p) := by
  unfold Centered at *
  simp only [times3, smul_comm m.m₁ a, smul_comm m.m₂ a, smul_comm m.m₃ a,
    ←smul_add,hp,smul_zero]

theorem center_add (hp : m.Centered p) (hv : m.Centered v) (t : ℝ) :
    m.Centered (radial t p v) := by
  unfold Centered at *
  simp only [radial,smul_add,smul_comm m.m₁ t,smul_comm m.m₂ t,smul_comm m.m₃ t]
  calc
    _ = (m.m₁ • v.a + m.m₂ • v.b + m.m₃ • v.c) +
        t • (m.m₁ • p.a + m.m₂ • p.b + m.m₃ • p.c) := by
          simp only [smul_add]; abel
    _ = 0 := by rw [hp,hv,smul_zero,add_zero]

theorem kin (m : Data) (a : ℝ) (v : Triple) :
    m.kinetic (times3 a v) = a^2 * m.kinetic v := by
  simp only [times3,Data.kinetic,mul_dot,dot_mul]
  ring

theorem pot (m : Data) (h : 0 < a) (p : Triple) :
    m.potential (times3 a p) = m.potential p / a := by
  simp only [Data.potential,←Triple.dist_x,←Triple.dist_y,←Triple.dist_z,pair_scale,
    PathForce.dist_smul,abs_of_pos h]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem ang (m : Data) (a b : ℝ) (p v : Triple) :
    m.angular (times3 a p) (times3 b v) = (a*b) • m.angular p v := by
  simp only [times3,Data.angular,scaled_cross,cross_scaled,smul_add,smul_smul]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul]
  ring

theorem ang_add (m : Data) (t : ℝ) (p v : Triple) :
    m.angular p (radial t p v) = m.angular p v := by
  simp [Data.angular,radial,cross_sum,cross_scaled,cross_self]

end
end Three.ScaleRay
