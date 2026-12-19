module

public import Tilt.Tick
public import Tilt.Eliminate
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-! Cartesian vector identities in the real and germ fields. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

abbrev Idx := Fin 3
abbrev V (F : Type) := Idx → F
abbrev Q (F : Type) := Idx → V F

section
variable {F : Type} [Field F] (D : Derivation ℤ F F) (x y : V F) (a : F)

def diffV (x : V F) : V F := fun i => D (x i)
theorem diffV_apply (i) : diffV D x i = D (x i) := rfl
theorem diffV_add : diffV D (x+y) = diffV D x + diffV D y :=
  funext fun _ => map_add D _ _
theorem diffV_sub : diffV D (x-y) = diffV D x - diffV D y :=
  funext fun _ => map_sub D _ _
theorem diffV_neg : diffV D (-x) = -diffV D x := funext fun _ => map_neg D _
theorem diffV_mul : diffV D (a • x) = a • diffV D x + D a • x := by
  ext i
  simp only [diffV,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D.leibniz]
  rw [mul_comm _ (D a)]

theorem diffDot : D (x ⬝ᵥ y) = diffV D x ⬝ᵥ y + x ⬝ᵥ diffV D y := by
  simp only [Matrix.vec3_dotProduct,diffV,map_add,D.leibniz,smul_eq_mul]
  ring

theorem diffCross : diffV D (x ⨯₃ y) = diffV D x ⨯₃ y + x ⨯₃ diffV D y := by
  ext i
  fin_cases i <;> simp [cross_apply,diffV,D.leibniz] <;> ring

theorem diffOrth (h : x ⬝ᵥ y = 0) : diffV D x ⬝ᵥ y = -(x ⬝ᵥ diffV D y) :=
  eq_neg_of_add_eq_zero_left (by rw [← diffDot,h,map_zero])

theorem diffUnit [CharZero F] (h : x ⬝ᵥ x = 1) : diffV D x ⬝ᵥ x = 0 := by
  have g := diffDot D x x
  rw [h,D.map_one_eq_zero,dotProduct_comm x] at g
  linear_combination -g/2

theorem dot_normal (x y : V F) : (x ⨯₃ y) ⬝ᵥ x = 0 := by rw [dotProduct_comm,dot_self_cross]
theorem dot_normal' (x y : V F) : (x ⨯₃ y) ⬝ᵥ y = 0 := by rw [dotProduct_comm,dot_cross_self]

end

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem dot_nonneg (x : V F) : 0 ≤ x ⬝ᵥ x := by
  rw [Matrix.vec3_dotProduct]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem dot_eq_zero {x : V F} (h : x ⬝ᵥ x = 0) : x = 0 := by
  change ∑ i, x i*x i = 0 at h
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (x j))).mp h i (Finset.mem_univ _))

theorem dot_pos {x : V F} (h : x ≠ 0) : 0 < x ⬝ᵥ x :=
  (dot_nonneg x).lt_of_ne (fun e => h (dot_eq_zero e.symm))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem dot_parallel {x y : V F} (h : x ⨯₃ y = 0) :
    (x ⬝ᵥ x) • y = (x ⬝ᵥ y) • x := by
  have e := cross_cross_eq_smul_sub_smul x y x
  rw [h,map_zero,LinearMap.zero_apply,dotProduct_comm y] at e
  exact sub_eq_zero.mp e.symm

class Roots (F : Type) [Field F] [LinearOrder F] where
  pos : ∀ x : F, 0 < x → ∃ y : F, 0 < y ∧ y^2 = x

instance : Roots ℝ := ⟨fun _ h => ⟨_,Real.sqrt_pos.mpr h,Real.sq_sqrt h.le⟩⟩
instance (C : Clock) : Roots C.FieldAt := ⟨C.positive_sqrt⟩

variable [Roots F]

def root (x : F) : F := if h : 0 < x then (Roots.pos x h).choose else 0

omit [IsStrictOrderedRing F] in
theorem root_pos {x : F} (h : 0 < x) : 0 < root x := by
  rw [root,dite_eq_left h]
  exact (Roots.pos x h).choose_spec.1

omit [IsStrictOrderedRing F] in
theorem root_sq {x : F} (h : 0 ≤ x) : root x ^ 2 = x := by
  rcases h.eq_or_lt with e | p
  · rw [← e,root,dite_eq_right (lt_irrefl _),sq,zero_mul]
  rw [root,dite_eq_left p]
  exact (Roots.pos x p).choose_spec.2

theorem root_real (x : ℝ) : root x = √x := by
  by_cases h : 0 < x
  · exact (sq_eq_sq₀ (root_pos h).le (Real.sqrt_nonneg _)).mp ((root_sq h.le).trans
      (Real.sq_sqrt h.le).symm)
  rw [root,dite_eq_right h,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]

def len (x : V F) := root (x ⬝ᵥ x)

theorem len_pos {x : V F} (h : x ≠ 0) : 0 < len x := root_pos (dot_pos h)
theorem len_sq (x : V F) : len x ^ 2 = x ⬝ᵥ x := root_sq (dot_nonneg x)
omit [IsStrictOrderedRing F] in
theorem len_sub (x y : V F) : len (x-y) = len (y-x) := by
  unfold len
  rw [← neg_sub y x,neg_dotProduct,dotProduct_neg,neg_neg]

end
end Tilt
