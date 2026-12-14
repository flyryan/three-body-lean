module

public import ThreeBody.SpaceNewtonRibbonPack

/-! # Two derivative bounds from the same packed integer test -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}

variable {f g G : ℝ → ℝ}

lemma digit_unique {i : ℤ} (hz : U + ((2^p:ℕ):ℤ) * V = Z + ((2^p:ℕ):ℤ) * (i:ℤ))
    (hu : U.natAbs ≤ a) (hv : Z.natAbs ≤ a) (hb : 2*a < 2^p) :
    V = i := by
  have hb' : 0 < ((2^p:ℕ):ℤ) := by positivity
  rcases lt_trichotomy V (i:ℤ) with hl|hl|hl
  · have hh := mul_le_mul_of_nonneg_left (show V+1 ≤ (i:ℤ) by omega) hb'.le
    rw [mul_add,mul_one] at hh
    omega
  · exact hl
  · have hh := mul_le_mul_of_nonneg_left (show (i:ℤ)+1 ≤ V by omega) hb'.le
    rw [mul_add,mul_one] at hh
    omega

lemma Rep.split (h : ∀ t, Rep p S x t n W b l Z (f t)) (hs : b < S)
    (hp : 0 < p) (hb : W + 2*a < 2^p) (mz : Fits p a (N+1) Z) :
    ∃ (u v : ℤ), u.natAbs ≤ a ∧ Fits p a N v ∧
      ∀ t, Rep p S x t (n+1) W b l v (f t - (u:ℝ)*x^(n%S)*t^(n/S)) := by
  obtain ⟨u,v,_,hz,_,hu,_⟩ := (h 0).peel hs
  have ⟨hu',hv⟩ := small_digit hp hb hu (hz ▸ mz)
  refine ⟨u,v,hu',hv,fun t => ?_⟩
  obtain ⟨w,j,r,he,hr,hw,hrep⟩ := (h t).peel hs
  have ⟨hw',_⟩ := small_digit hp hb hw (he ▸ mz)
  have ej := digit_unique (he.symm.trans hz) hw' hu' (by omega)
  subst j
  have ew : w = u := by omega
  subst w
  rw [hr, mul_right_comm (u:ℝ),add_sub_cancel_left]
  exact hrep

lemma bounded_term {d : ℝ} (hd : |d| ≤ a) (ht : |t| ≤ 1)
    (hn : i ≤ J) : |d*t^i| ≤ a ∧ |d*(i:ℝ)*t^(i-1)| ≤ (a:ℝ)*J ∧
      |d*(i:ℝ)*(i-1:ℕ)*t^(i-1-1)| ≤ (a:ℝ)*J*J := by
  have h1 : |d*(i:ℝ)| ≤ (a:ℝ)*J := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (i:ℝ) by positivity)]
    exact mul_le_mul hd (by exact_mod_cast hn) (by positivity) (by positivity)
  have h2 : |d*(i:ℝ)*(i-1:ℕ)| ≤ (a:ℝ)*J*J := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ((i-1:ℕ):ℝ) by positivity)]
    exact mul_le_mul h1 (by exact_mod_cast (show i-1 ≤ J by omega)) (by positivity) (by positivity)
  have sub (n : ℕ) (r : ℝ) : |r*t^n| ≤ |r| := by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  exact ⟨(sub _ _).trans hd,(sub _ _).trans h1,(sub _ _).trans h2⟩

lemma step_bound {d r z : ℝ} (h : |d| ≤ r) (he : |z-d| ≤ N*r) :
    |z| ≤ ((N+1:ℕ):ℝ)*r := by
  have ha : |z| ≤ |z-d|+|d| := by simpa using abs_add_le (z-d) d
  push_cast
  linarith

theorem Rep.jet (h : ∀ t, Rep p S x t n W b l Z (f t)) (hs : b < S)
    (hp : 0 < p) (hb : W + 2*a < 2^p) (hx : |x| ≤ 1) (ht : |t| ≤ 1)
    (hl : l ≤ n + N) (hj : n + N ≤ J) (mz : Fits p a N Z)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (G t) t) :
    |f t| ≤ (N:ℝ)*a ∧ |g t| ≤ (N:ℝ)*(a*J:ℝ) ∧ |G t| ≤ (N:ℝ)*(a*J*J:ℝ) := by
  induction N generalizing f g G n Z with
  | zero =>
    have ef : f = fun _ => 0 := funext fun u => (h u).stop (by omega)
    subst f
    have eg : g = fun _ => 0 := funext fun u =>
      (df u).unique (hasDerivAt_const _ _)
    subst g
    have eh := (dg t).unique (hasDerivAt_const _ _)
    simp [eh]
  | succ N ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := Rep.split h hs hp hb mz
    let d := (u:ℝ) * x^(n%S)
    let i := n/S
    have hd : |d| ≤ a := by
      unfold d
      rw [abs_mul, abs_pow]
      refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans ?_
      exact_mod_cast (show |u| ≤ (a:ℤ) from abs_le.mpr (by omega))
    have hf (r : ℝ) : HasDerivAt (fun z => f z - d*z^i)
        (g r - d*(i:ℝ)*r^(i-1)) r := by
      rw [mul_assoc]
      exact (df r).sub ((hasDerivAt_pow i r).const_mul d)
    have hg (r : ℝ) : HasDerivAt (fun z => g z - d*(i:ℝ)*z^(i-1))
        (G r - d*(i:ℝ)*(i-1:ℕ)*r^(i-1-1)) r := by
      rw [mul_assoc (d*(i:ℝ))]
      exact (dg r).sub ((hasDerivAt_pow (i-1) r).const_mul (d*(i:ℝ)))
    have hi : i ≤ J := (Nat.div_le_self _ _).trans (by omega)
    obtain ⟨e₁,e₂,e₃⟩ := bounded_term hd ht hi
    have ⟨h₁,h₂,h₃⟩ := ih (f:=fun z => f z - d*z^i)
      (g:=fun z => g z - d*(i:ℝ)*z^(i-1))
      (G:=fun z => G z - d*(i:ℝ)*(i-1:ℕ)*z^(i-1-1))
      hw (by omega) (by omega) hv hf hg
    exact ⟨step_bound e₁ h₁,step_bound e₂ h₂,step_bound e₃ h₃⟩

end Ribbon

end Newton

end ThreeBody.Space
