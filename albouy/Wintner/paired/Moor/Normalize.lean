module

public import Moor.Cubic

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
variable {W U V x y z : ps}
local notation "hh" => (pc (1/2:ℝ))
lemma twice : 2*hh=1:=by
  rw [show (2:ps)=pc 2 by simp only [map_ofNat],←map_mul,show (2:ℝ)*(1/2)=1 by norm_num,map_one]
lemma two_ne : (2:ps)≠0:=by
  intro h
  have a:=twice
  rw [h,zero_mul] at a
  exact zero_ne_one a
lemma branch (a:Read f A)
    (b:Cubic g W (2*W*x) (W*y) (W*z))
    (e:∀ᶠ s in atTop,f s*f s*g s=1) :
    Cubic f A (-A*x) (hh*A*(3*x^2-y)) (hh*A*(-5*x^3+3*x*y-z)):=by
  have d:=(Triple.mk a rfl rfl).plus_one
  obtain ⟨d₀,d₁,d₂,d₃⟩:=(((d.prod d).prod b).agree (Cubic.const 1) e)
  rw [map_one] at d₀
  have n:A*A*W≠0:=d₀ ▸ one_ne_zero
  have r:2*A*W≠0:=mul_ne_zero (mul_ne_zero two_ne (left_ne_zero_of_mul
    (left_ne_zero_of_mul n))) (right_ne_zero_of_mul n)
  have j:row f 1= -A*x:=by
    apply mul_left_cancel₀ r
    linear_combination d₁
  have k:row f 2=hh*A*(3*x^2-y):=by
    rw [j] at d₂
    apply mul_left_cancel₀ r
    linear_combination d₂ - W*A^2*(3*x^2-y)*twice
  refine ⟨⟨a,j,k⟩,?_⟩
  rw [j,k] at d₃
  apply mul_left_cancel₀ r
  linear_combination d₃ + W*A^2*(2*x^3-2*x*y+z)*twice

end Moor
