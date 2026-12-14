module

public import ThreeBody.SpaceNewtonSecDigits

/-! # Secants of the encoded residual and its first derivative in time. -/
@[expose] public section
noncomputable section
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

lemma secant (h : ∀ x t, Rep p S x t n W b l Z (f x t)) (hs : b < S)
    (hp : 0 < p) (hb : W + 2*a < 2^p) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (hl : l ≤ n + N) (mz : Fits p a N Z) :
    |f x t - f y t| ≤ (N:ℝ)*(a*S*|x-y|:ℝ) := by
  induction N generalizing f n Z with
  | zero => simp [(h x t).stop (by omega),(h y t).stop (by omega)]
  | succ N ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := common hs hp hb mz h
    have hm := digit_lip (S:=S) (n:=n%S) hx hy hu (Nat.mod_lt n (by omega)).le
    exact collect (mul_pow_bound ht hm (n/S)) (ih hw (by omega) hv)

lemma mixed (h : ∀ x t, Rep p S x t n W b l Z (f x t)) (hs : b < S)
    (hp : 0 < p) (hb : W + 2*a < 2^p) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (hl : l ≤ n + N) (hj : n + N ≤ J) (mz : Fits p a N Z)
    (df : ∀ x t, HasDerivAt (f x) (f₁ x t) t) :
    |f₁ x t - f₁ y t| ≤ (N:ℝ)*(a*S*|x-y| * J:ℝ) := by
  induction N generalizing f f₁ n Z with
  | zero =>
    have he (u : ℝ) : f u = fun _ => 0 := funext fun z => (h u z).stop (by omega)
    have hv (u : ℝ) : f₁ u t = 0 := by
      have hh := df u t
      rw [he] at hh
      exact hh.unique (hasDerivAt_const t 0)
    simp [hv]
  | succ N ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := common hs hp hb mz h
    let d (x : ℝ) := (u:ℝ)*x^(n%S)
    let i := n/S
    have hf (w z : ℝ) : HasDerivAt (fun z => f w z - d w*z^i)
        (f₁ w z - d w*(i:ℝ)*z^(i-1)) z := by
      rw [mul_assoc]
      exact (df w z).sub ((hasDerivAt_pow i z).const_mul (d w))
    have hm : |d x - d y| ≤ (a*S*|x-y|:ℝ) :=
      digit_lip hx hy hu (Nat.mod_lt n (by omega)).le
    have hi : i ≤ J := (Nat.div_le_self _ _).trans (by omega)
    have hk : |d x*i - d y*i| ≤ (a*S*|x-y| * J:ℝ) := by
      rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ (i:ℝ) by positivity)]
      exact mul_le_mul hm (by exact_mod_cast hi) (by positivity) (by positivity)
    exact collect (mul_pow_bound ht hk (i-1)) (ih hw (by omega) (by omega) hv hf)

lemma code_secant (ha : ∀ x t, Code.Says L.bits L.stride x t A₀ (f x t))
    (hp : 0 < L.bits) (hg : L.accepts A₀ = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    |f x t - f y t| ≤ (L.tol:ℝ)*L.stride*|x-y| := by
  obtain ⟨hs,hl,hb,hz⟩ := Layout.accepts_iff.mp hg
  simpa only [Layout.tol,Nat.cast_mul,mul_assoc] using
    (secant ha hs hp hb hx hy ht (by omega) hz)

lemma code_mixed (ha : ∀ x t, Code.Says L.bits L.stride x t A₀ (f x t))
    (hp : 0 < L.bits) (hg : L.accepts A₀ = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (df : ∀ x t, HasDerivAt (f x) (f₁ x t) t) :
    |f₁ x t - f₁ y t| ≤ (L.tol:ℝ)*L.stride*|x-y| * L.places := by
  obtain ⟨hs,hl,hb,hz⟩ := Layout.accepts_iff.mp hg
  simpa only [Layout.tol,Nat.cast_mul,mul_assoc] using
    (mixed (J:=L.places) ha hs hp hb hx hy ht (by omega) (by omega) hz df)

end Ribbon.Sec

end Newton

end ThreeBody.Space
