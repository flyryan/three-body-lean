module

public import ThreeBody.SpaceNewtonRibbonPhysical
public import ThreeBody.SpaceNewtonDecodeSlope

/-! # The same checked digit bounds also control the variation in the launch parameter. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

lemma powers (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |x^n-y^n| ≤ n*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',show x*x^n-y*y^n = x*(x^n-y^n)+(x-y)*y^n by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hx).trans ih)
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy))

lemma common (hs : b < S) (hp : 0 < p) (hb : W + 2*a < 2^p)
    (mz : Fits p a (N+1) Z) (h : ∀ x t, Rep p S x t n W b l Z (f x t)) :
    ∃ (u v : ℤ), u.natAbs ≤ a ∧ Fits p a N v ∧
      ∀ x t, Rep p S x t (n+1) W b l v (f x t - (u:ℝ)*x^(n%S)*t^(n/S)) := by
  obtain ⟨u,v,_,hz,_,hu,_⟩ := (h 0 0).peel hs
  have ⟨hu',hv⟩ := small_digit hp hb hu (hz ▸ mz)
  refine ⟨u,v,hu',hv,fun x t => ?_⟩
  obtain ⟨w,j,r,he,hr,hw,hrep⟩ := (h x t).peel hs
  have ⟨hw',_⟩ := small_digit hp hb hw (he ▸ mz)
  have ej := digit_unique (he.symm.trans hz) hw' hu' (by omega)
  subst j
  have ew : w = u := by omega
  subst w
  rw [hr,mul_right_comm (u:ℝ),add_sub_cancel_left]
  exact hrep

lemma digit_lip (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : Z.natAbs ≤ a) (hk : n ≤ S) :
    |(Z:ℝ)*x^n - (Z:ℝ)*y^n| ≤ a*S*|x-y| := by
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul (by exact_mod_cast (show |Z| ≤ (a:ℤ) from abs_le.mpr (by omega)))
    ((powers hx hy n).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)))
    (abs_nonneg _) (by positivity)

lemma mul_pow_bound (ht : |t| ≤ 1) {d' : ℝ} (h : |x-y| ≤ d') (n : ℕ) :
    |x*t^n-y*t^n| ≤ d' := by
  rw [← sub_mul,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans h

lemma collect {z₁ z₂ d₁ d₂ r : ℝ} (h : |d₁-d₂| ≤ r)
    (he : |(z₁-d₁)-(z₂-d₂)| ≤ N*r) : |z₁-z₂| ≤ ((N+1:ℕ):ℝ)*r := by
  apply step_bound h
  convert he using 2
  ring

end Ribbon.Sec

end Newton

end ThreeBody.Space
