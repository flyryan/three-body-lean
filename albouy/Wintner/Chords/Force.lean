module

public import Chords.View

/-! Acceleration from all chords parallel to one direction, in planar coordinates. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

def slope (x y : ι → F) (r : F) (i : ι) := y i + r*x i

def kick (t : F) := t * |t|⁻¹ ^ 3

def part (x y : ι→F) (r : F) (i j : ι) :=
  if slope x y r j = slope x y r i then kick (x j-x i) else 0

def load [Fintype ι] (m x y : ι→F) (r : F) (i : ι) :=
  ∑ j, m j * part x y r i j

theorem kick_zero : kick (0:F)=0 := by simp [kick]

omit [IsStrictOrderedRing F] in
theorem kick_neg (t : F) : kick (-t)= -kick t := by rw [kick,kick,abs_neg,neg_mul]

theorem part_self (x y : ι → F) (r : F) (i) : part x y r i i = 0 := by
  simp [part,kick_zero]

omit [IsStrictOrderedRing F] in
theorem flip_part (x y : ι → F) (r : F) (i j) :
    part x y r j i = -part x y r i j := by
  by_cases g : slope x y r j = slope x y r i
  · rw [part,part,ite_eq_left g,ite_eq_left g.symm,←neg_sub,kick_neg]
  rw [part,part,ite_eq_right g,ite_eq_right (Ne.symm g),neg_zero]

theorem moment (x y : ι → F) (r : F) (i j) :
    0 ≤ (x j-x i) * part x y r i j := by
  rw [part];split
  · rw [kick,←mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (by positivity)
  simp

omit [IsStrictOrderedRing F] in
theorem constant_on (x y : ι → F) (r : F) (i j) :
    (slope x y r j-slope x y r i) * part x y r i j = 0 := by
  rw [part];split
  · next h => rw [h,sub_self,zero_mul]
  rw [mul_zero]

variable [Roots F]

theorem scaled {u : V F} (hu : u≠0) (r : F) : len (r • u)/len u=|r| := by
  have nn (x : V F) : 0 ≤ len x := by
    by_cases g : x=0
    · have p := len_sq x
      rw [g,zero_dotProduct,sq_eq_zero_iff] at p
      exact (g.symm ▸ p.symm.le : (0:F) ≤ len x)
    exact (len_pos g).le
  apply (sq_eq_sq₀ (div_nonneg (nn _) (nn _)) (abs_nonneg _)).mp
  rw [div_pow,len_sq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    sq_abs]
  have z := (len_pos hu).ne'
  rw [←len_sq];field_simp

end Chords
