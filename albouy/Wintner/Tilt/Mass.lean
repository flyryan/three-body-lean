module

public import Tilt.Triple

/-! Positive Newtonian data and the inner product on the label coordinates. -/
@[expose] public section
noncomputable section
namespace Tilt

structure System where
  G : ℝ
  gpos : 0 < G
  m : V ℝ
  pos : ∀ i, 0 < m i

namespace System

variable (M : System) {F : Type} [Field F] [Algebra ℝ F]

def mass (i : Idx) : F := algebraMap ℝ F (M.m i)
def grav : F := algebraMap ℝ F M.G
def total : F := M.mass 0 + M.mass 1 + M.mass 2
def lower (x : V F) : V F := fun i => M.mass i * x i
def ip (x y : V F) : F := M.lower x ⬝ᵥ y
def axial (y : V F) : F := M.ip 1 y

theorem ip_eq (x y : V F) : M.ip x y =
    M.mass 0*x 0*y 0 + M.mass 1*x 1*y 1 + M.mass 2*x 2*y 2 :=
  Matrix.vec3_dotProduct _ _

theorem axial_eq (y : V F) :
    M.axial y = M.mass 0*y 0 + M.mass 1*y 1 + M.mass 2*y 2 := by
  simp [axial, ip_eq]

theorem axial_one : M.axial (1 : V F) = M.total := by simp [axial_eq,total]

theorem ip_swap (x y : V F) : M.ip x y = M.ip y x := by rw [ip_eq,ip_eq]; ring
theorem ip_add (x y z : V F) : M.ip x (y+z) = M.ip x y+M.ip x z := dotProduct_add _ _ _
theorem ip_sub (x y z : V F) : M.ip x (y-z) = M.ip x y-M.ip x z := dotProduct_sub _ _ _
theorem ip_scale (x y : V F) (a : F) : M.ip x (a • y) = a*M.ip x y := dotProduct_smul a _ _
theorem ip_neg (x y : V F) : M.ip x (-y) = -M.ip x y := dotProduct_neg _ _
theorem ip_zero (x : V F) : M.ip x 0 = 0 := dotProduct_zero _
theorem ip_scaleL (x y : V F) (a : F) : M.ip (a • x) y = a*M.ip x y := by
  rw [ip_swap,ip_scale,ip_swap]
theorem axial_scale (a : F) (x : V F) : M.axial (a • x) = a*M.axial x := M.ip_scale _ _ _

theorem diff_ip {D : Derivation ℤ F F} (h : Kills D ℝ) (x y : V F) :
    D (M.ip x y) = M.ip (diffV D x) y + M.ip x (diffV D y) := by
  have e : diffV D (M.lower x) = M.lower (diffV D x) := by
    ext i
    simp [diffV,lower,mass,D.leibniz,h (M.m i)]
  rw [ip,diffDot,e]
  rfl

theorem diff_axial {D : Derivation ℤ F F} (h : Kills D ℝ) (x : V F) :
    D (M.axial x) = M.axial (diffV D x) := by
  have e : diffV D 1 = 0 := funext fun _ => D.map_one_eq_zero
  rw [axial,M.diff_ip h,e,M.ip_swap 0,M.ip_zero,zero_add]
  rfl

theorem mass_ne (i : Idx) : (M.mass i : F) ≠ 0 :=
  (map_ne_zero _).mpr (M.pos i).ne'

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem mass_pos (i : Idx) : (0:F) < M.mass i := lift_pos (M.pos i)
theorem grav_pos : (0:F) < M.grav := lift_pos M.gpos
theorem total_pos : (0:F) < M.total :=
  add_pos (add_pos (M.mass_pos 0) (M.mass_pos 1)) (M.mass_pos 2)

theorem ip_pos {x : V F} (hx : x ≠ 0) : 0 < M.ip x x := by
  have h (i : Idx) : 0 ≤ M.mass i*x i*x i := by
    rw [mul_assoc]
    exact mul_nonneg (M.mass_pos i).le (mul_self_nonneg _)
  change 0 < ∑ i, M.mass i*x i*x i
  apply (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h i)).lt_of_ne
  intro e
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp e.symm
  apply hx
  ext i
  have z := a i (Finset.mem_univ _)
  rw [mul_assoc] at z
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (M.mass_ne i))

end System

structure Label (M : System) {F : Type} [Field F] [Algebra ℝ F] (A B : V F) : Prop where
  ca : M.axial A = 0
  cb : M.axial B = 0
  aa : M.ip A A = 1
  bb : M.ip B B = 1
  ab : M.ip A B = 0

namespace Label
variable {M : System} {F : Type} [Field F] [Algebra ℝ F] {A B : V F}
  (l : Label M A B)
include l

theorem ba : M.ip B A = 0 := (M.ip_swap B A).trans l.ab

theorem expand [LinearOrder F] [IsStrictOrderedRing F] (x : V F) (c : M.axial x = 0) :
    x = (M.ip A x) • A + (M.ip B x) • B := by
  have h := dual_rows (M.lower A) (M.lower B) ((M.total:F)⁻¹ • M.lower 1) A B 1
    l.aa l.ab ((M.ip_swap A 1).trans l.ca) l.ba l.bb ((M.ip_swap B 1).trans l.cb)
    (by rw [smul_dotProduct]; change (M.total:F)⁻¹ * M.axial A = 0; rw [l.ca,mul_zero])
    (by rw [smul_dotProduct]; change (M.total:F)⁻¹ * M.axial B = 0; rw [l.cb,mul_zero])
    (by rw [smul_dotProduct]; change (M.total:F)⁻¹ * M.axial 1 = 1
        rw [M.axial_one,inv_mul_cancel₀ M.total_pos.ne']) x
  have z : ((M.total:F)⁻¹ • M.lower (1 : V F)) ⬝ᵥ x = 0 :=
    (smul_dotProduct _ _ _).trans (by change (M.total:F)⁻¹ * M.axial x = 0; rw [c,mul_zero])
  rw [z,zero_smul,add_zero] at h
  exact h

end Label
end Tilt
