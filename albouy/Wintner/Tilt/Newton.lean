module

public import Tilt.Edges

/-! Physical equations. `V` means Cartesian coordinates with the Euclidean
dot product and `Q` is an ordered triple. The self term in the acceleration
is zero. The assumptions exclude zero distances between different bodies. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

theorem pairs {A : Type} [AddCommMonoid A] (h : Idx → Idx → A) (d : ∀ i, h i i = 0) :
    ∑ i, ∑ j, h i j = (h 0 1 + h 1 0) + (h 1 2 + h 2 1) + (h 2 0 + h 0 2) := by
  simp only [Fin.sum_univ_three,d]
  simp only [add_zero,zero_add]
  ac_rfl

variable {F : Type} [Field F]

def plane (q : Q F) : V F := (q 0-q 2) ⨯₃ (q 1-q 2)
def Apart (q : Q F) := ∀ i j, i ≠ j → q i ≠ q j
def comp (q : Q F) (e : V F) : V F := fun i => q i ⬝ᵥ e

namespace System
variable [Algebra ℝ F] (M : System)

def aggregate (q : Q F) : V F := ∑ i, (M.mass i:F) • q i
def center (q : Q F) : V F := (M.total:F)⁻¹ • M.aggregate q
def centered (q : Q F) : Q F := fun i => q i - M.center q
def spin (q v : Q F) : V F := M.aggregate fun i => q i ⨯₃ v i
def angular (q v : Q F) : V F := M.spin (M.centered q) (M.centered v)

theorem projection (q : Q F) (e : V F) : M.aggregate q ⬝ᵥ e = M.axial (comp q e) := by
  simp only [aggregate,Fin.sum_univ_three,add_dotProduct,smul_dotProduct,smul_eq_mul,
    axial_eq,comp]

theorem difference (q : Q F) (i j) :
    M.centered q i - M.centered q j = q i - q j := sub_sub_sub_cancel_right _ _ _

theorem plane_centered (q : Q F) : plane (M.centered q) = plane q := by
  rw [plane,difference,difference]; rfl

theorem apart_centered {q : Q F} (h : Apart q) : Apart (M.centered q) :=
  fun i j n e => h i j n (sub_eq_zero.mp (by rw [← M.difference q, e,sub_self]))

theorem diff_aggregate {D : Derivation ℤ F F} (h : Kills D ℝ) (q : Q F) :
    diffV D (M.aggregate q) = M.aggregate (fun i => diffV D (q i)) := by
  simp only [aggregate,Fin.sum_univ_three,diffV_add,diffV_mul]
  have g (i) : D (M.mass i) = 0 := h _
  simp only [g,zero_smul,add_zero]

variable [LinearOrder F]

theorem balance [IsStrictOrderedRing F] (q : Q F) : M.aggregate (M.centered q) = 0 := by
  have e : M.aggregate (M.centered q) = M.aggregate q - (M.total:F) • M.center q := by
    simp only [aggregate,centered,Fin.sum_univ_three,smul_sub,total,add_smul]
    abel
  rw [e,center,smul_smul,mul_inv_cancel₀ M.total_pos.ne',one_smul,sub_self]

omit [LinearOrder F] in
theorem diff_center {D : Derivation ℤ F F} (h : Kills D ℝ) (q : Q F) :
    diffV D (M.center q) = M.center (fun i => diffV D (q i)) := by
  have nt : D (M.total:F) = 0 := by
    rw [total,map_add,map_add]
    simp only [mass,h (M.m 0),h (M.m 1),h (M.m 2),add_zero]
  rw [center,diffV_mul,diff_aggregate M h,D.leibniz_inv,nt,smul_zero,zero_smul,add_zero]
  rfl

variable [Roots F]

def interaction (q : Q F) (i j : Idx) : F := M.grav / len (q i - q j)^3
def accel (q : Q F) (i : Idx) : V F :=
  ∑ j, (M.mass j * M.interaction q i j) • (q j - q i)

theorem pair_coeff (q : Q F) (i j) : M.interaction q j i = M.interaction q i j := by
  rw [interaction,interaction,len_sub]

theorem accel_centered (q : Q F) : M.accel (M.centered q) = M.accel q := by
  ext i
  simp only [accel,interaction,M.difference]

theorem net (q : Q F) : M.aggregate (M.accel q) = 0 := by
  let f (i j) := (M.mass i : F) • ((M.mass j * M.interaction q i j) • (q j - q i))
  have c (i j) : f i j + f j i = 0 := by
    dsimp only [f]
    rw [M.pair_coeff q i j, ← neg_sub (q j) (q i),smul_smul,smul_smul,
      mul_left_comm (M.mass j : F) (M.mass i),smul_neg,add_neg_cancel]
  unfold aggregate accel
  simp only [Finset.smul_sum]
  rw [pairs f (by intro i; simp [f]),c,c,c,add_zero,add_zero]

theorem torque (q : Q F) : M.spin q (M.accel q) = 0 := by
  let f (i j) := (M.mass i : F) • (q i ⨯₃ ((M.mass j * M.interaction q i j) • (q j - q i)))
  have c (i j) : f i j + f j i = 0 := by
    simp only [f,map_smul,map_sub,cross_self,sub_zero,smul_smul,M.pair_coeff q i j]
    rw [← cross_anticomm (q i) (q j),mul_left_comm (M.mass j : F) (M.mass i),
      smul_neg,add_neg_cancel]
  unfold spin aggregate accel
  simp only [map_sum,Finset.smul_sum]
  rw [pairs f (by intro i; simp [f]),c,c,c,add_zero,add_zero]

end System

variable [Algebra ℝ F] [LinearOrder F] [Roots F]

structure Track (D : Derivation ℤ F F) (M : System) (q v : Q F) : Prop where
  constant : Kills D ℝ
  centered : M.aggregate q = 0
  first : ∀ i, diffV D (q i) = v i
  second : ∀ i, diffV D (v i) = M.accel q i
  apart : Apart q

namespace Track
variable {D : Derivation ℤ F F} {M : System} {q v : Q F}
theorem normalize [IsStrictOrderedRing F] (h : Kills D ℝ) (n : Apart q)
    (a : ∀ i, diffV D (q i) = v i) (b : ∀ i, diffV D (v i) = M.accel q i) :
    Track D M (M.centered q) (M.centered v) := by
  refine ⟨h,M.balance q,?_,?_,M.apart_centered n⟩
  · intro i
    simp only [System.centered,diffV_sub,M.diff_center h,a]
  intro i
  simp only [System.centered,diffV_sub,M.diff_center h,b,M.accel_centered]
  change M.accel q i - M.center (M.accel q) = M.accel q i
  rw [System.center,M.net,smul_zero,sub_zero]

theorem fixed (s : Track D M q v) : diffV D (M.spin q v) = 0 := by
  rw [System.spin,M.diff_aggregate s.constant]
  simp only [diffCross,s.first,s.second,cross_self,zero_add]
  exact M.torque q

end Track
end Tilt
