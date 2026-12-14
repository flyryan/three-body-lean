module

public import ThreeBody.SpaceNewtonDecodePair

/-! # Explicit one-sided secant bounds on the whole symmetric interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

lemma symmetric (p : Coeff) (hx : |x| ≤ 1) : |ev p x| ≤ cost p := by
  induction p with
  | nil => simp [ev,cost]
  | cons c l ih =>
    rw [ev,cost,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

lemma product_lip (p : Coeff) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : |ev p y - ev p x| ≤ d) :
    |y * ev p y - x * ev p x| ≤ (cost p:ℝ) * |y-x| + d := by
  rw [show y * ev p y - x * ev p x = ev p y * (y-x) + x * (ev p y - ev p x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (symmetric p hy) (abs_nonneg _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans he

lemma tail_lip (p : Coeff) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |ev p y - ev p x| ≤ (tailCost p:ℝ) * |y-x| := by
  induction p with
  | nil => simp [ev,tailCost]
  | cons c l ih =>
    rw [ev,ev,add_sub_add_left_eq_sub,tailCost,Int.cast_add,Int.cast_natCast,add_mul]
    exact product_lip l hx hy ih

lemma square_lip (p : Coeff) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |y * (y * ev p y) - x * (x * ev p x)| ≤
      (2*(cost p:ℝ) + tailCost p) * |y-x| := by
  have he := product_lip (0::p) hx hy (tail_lip (0::p) hx hy)
  simp only [cost,Int.natAbs_zero,zero_add,ev,Int.cast_zero,tailCost,Int.cast_add,
    Int.cast_natCast] at he
  linarith only [he]

lemma sign_abs (a : ℤ) : |(sign a:ℝ)| = 1 := by unfold sign; split <;> norm_num
lemma sign_mul (a : ℤ) : (sign a:ℝ)*a = |(a:ℝ)| := by
  unfold sign
  split
  · rename_i h
    rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ a)]; norm_num
  rename_i h
  rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h : (a:ℝ) < 0)]; norm_num

/-- Orienting by the sign of the remaining linear coefficient gives
a quantitative lower slope, without sampling the derivative. -/
theorem secant (p : Coeff) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : x ≤ y) :
    (gain p:ℝ)*(y-x) ≤ (sign (linear p):ℝ)*(ev p y - ev p x) := by
  cases p with
  | nil => simp [gain,linear,ev,cost,tailCost]
  | cons a p =>
    cases p with
    | nil => simp [gain,linear,ev,cost,tailCost]
    | cons b l =>
      have he := square_lip l hx hy
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
      have hu : |(sign b:ℝ)*(y*(y*ev l y)-x*(x*ev l x))| ≤
          (2*(cost l:ℝ)+tailCost l) * (y-x) := by
        rwa [abs_mul,sign_abs,one_mul]
      have hd := (abs_le.mp hu).1
      simp only [gain,linear,List.drop_succ_cons,List.drop_zero,List.headD_cons,ev,
        Int.cast_sub,Int.cast_abs,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
      rw [← sign_mul]
      linarith only [hd]

end Ribbon.Recover

end Newton

end ThreeBody.Space
