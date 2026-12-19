module

public import Ridge.Detect

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

/-- Two nonhorizontal edges at the same profile have the same absolute
slope, even if their orientations with respect to Y differ. -/
lemma divide_rate {u v h k r d e t p a₀ : ℝ}
    (a : u^2 = d^2+h^2) (b : v^2=e^2+k^2)
    (f : t*u^2=r^2) (g : t*v^2=p^2)
    (l : d=s*r) (m : e=s*p) (hr : h≠0)
    (w : |r|=a₀*|h|) : |p|=a₀*|k| := by
  have y : p^2*h^2=r^2*k^2 := by
    rw [l] at a;rw [m] at b
    linear_combination v^2*f - u^2*g - p^2*a + r^2*b
  have z : |p| * |h|=|r| * |k| := by
    have e' : (|p| * |h|)^2=(|r| * |k|)^2 := by
      rw [mul_pow,mul_pow,sq_abs,sq_abs,sq_abs,sq_abs]; exact y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e' with i|i
    · exact i
    linarith [mul_nonneg (abs_nonneg p) (abs_nonneg h),mul_nonneg (abs_nonneg r) (abs_nonneg k)]
  apply mul_right_cancel₀ (abs_ne_zero.mpr hr)
  rw [z,w];ring

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma transfer (h : Apart u)
    (f : Hit (angle u x) (tall m u y) (offset m u x k) r s i j)
    {a b' : ι} (w : tag m u a b'=tag m u i j) :
    Hit (angle u x) (tall m u y) (offset m u x k) r s a b' := by
  have a₁ := (p.split h i j).mpr ⟨f.height,f.side⟩
  have a₂ : mixed (tag m u a b') := by rw [w];exact a₁
  obtain ⟨l,t⟩ := (p.split h a b').mp a₂
  obtain ⟨d,_,g⟩ := p.coordinate h i j
  obtain ⟨e,_,n⟩ := p.coordinate h a b'
  have g₁ := p.mark h a₁
  have g₂ := p.mark h a₂
  rw [w] at g₂ n
  have q : spine k (tag m u i j)/width k (tag m u i j)=r := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr f.side.symm)
    rw [←g₁,f.flip.line]
  rw [q] at g₂ g₁
  exact (Hit.flip (show Hit _ _ _ r s b' a from
    ⟨l.symm,t.symm,g₂,divide_rate d e g n g₁ g₂
      (sub_ne_zero.mpr f.height.symm) f.flip.rate⟩))
end Oriented

end Ridge
