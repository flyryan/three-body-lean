module

public import Moor.Rule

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
variable {p₁ q₁ u₁ w₁ t₁ r₁ x₁ y₁:ℝ}

lemma common {d:ℝ} (b:Low d p₁ q₁ t₁ r₁)
    (w:Response d h j j p₁ q₁ x₁ y₁ u₁ w₁) (e:h≠j) (l:u₁=a*t₁) (y:w₁=a*r₁)
    (c:d=2 ∧ a=4*h/3-5*j ∨ d=3 ∧ a= -4*j) :
    t₁=0:=by
  subst u₁ w₁
  obtain ⟨i,k,l⟩:=b
  obtain ⟨p,q,w⟩:=w
  apply (mul_eq_zero.mp (show (h-j)*t₁=0 from ?_)).resolve_left (sub_ne_zero.mpr e)
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have z:p₁= -3/4*t₁:=by linarith
    rw [z] at k l p w
    have x:q₁= -9/28*t₁:=by linarith
    rw [x] at l q w
    have t:r₁=3/7*t₁:=by linarith
    rw [t] at w
    linarith
  · have z:p₁= -3/5*t₁:=by linarith
    rw [z] at k l p w
    have x:q₁= -9/40*t₁:=by linarith
    rw [x] at l q w
    have t:r₁=21/40*t₁:=by linarith
    rw [t] at w
    linarith

lemma Shift.test (v:Shift n A B C₀ P Q T H) (r:Ray A (2/3) h)
    (s:Ray B 1 j) (u:Ray C₀ 1 j) (e:h≠j) (l:dc T=a*cc T) (y:dc H=a*cc H)
    (c:n=2 ∧ a=4*h/3-5*j ∨ n=3 ∧ a= -4*j) :
    cc T=0:=by
  apply common (v.bottom r s u) (v.response r s u) e l y
  rcases c with ⟨rfl,h₀⟩|⟨rfl,h₀⟩
  · exact .inl ⟨by norm_num,h₀⟩
  · exact .inr ⟨by norm_num,h₀⟩

end Moor
