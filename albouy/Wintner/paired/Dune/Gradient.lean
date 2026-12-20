module

public import Dune.Split

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
def gradient (x y:ℝ→V ℝ) (r:ℝ→ℝ) (W:V ℝ) (c t:ℝ) :=
  t*(W ⬝ᵥ (leg c (x t)-leg c (y t)))/r t

namespace Slice
variable (p:Slice x y n r r₀ X A Z)
include p

lemma increments (w:W ⬝ᵥ Z=0) :
    Read (fun t=>t*((W ⬝ᵥ y t)-(W ⬝ᵥ x t))/r t) 0 := by
  have q:=project p.axis W
  rw [w,map_zero] at q
  apply Quay.vanish p.front_read (by simp) q
  filter_upwards [p.shift,p.weight,p.positive] with t u v b
  have a:=congrArg (fun Y=>W ⬝ᵥ Y) u
  simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul] at a
  rw [←mul_div_assoc,div_eq_iff b,v]
  linear_combination (Z ⬝ᵥ n t)*a

lemma response (w:W ⬝ᵥ Z=0) (b:Read (invL x) α) (d:Read (invL y) α) (c:ℝ) :
    Read (gradient x y r W c)
      (pc c*(line (W ⬝ᵥ X) (W ⬝ᵥ A) * (3*line (Z ⬝ᵥ X) (Z ⬝ᵥ A)*α^5))) := by
  have h:=(Brine.fixed c).mul (((p.one.onto W).mul (p.slope_read b d)).sub
    ((p.increments w).mul (d.pow 3)))
  rw [zero_mul,sub_zero] at h
  refine h.congr ?_
  filter_upwards with t
  simp only [gradient,leg,slope,invL,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

lemma load_read (f:View Z W N) (h:N ⬝ᵥ X=0) (k:N ⬝ᵥ A=0)
    {u₀:ℝ} (j:W ⬝ᵥ A=u₀*(W ⬝ᵥ X)) (c:ℝ) :
    let e:=piece Z W c X A
    Read (gradient x y r W c) (line 1 u₀ * Jetty.load e.path e.weight e.a e.x) := by
  have g:W ⬝ᵥ Z=0:=by rw [dotProduct_comm,f.flat]
  have a:=p.response g (p.one.inverse f h k c p.apart).2 (p.two.inverse f h k c p.apart).2 c
  dsimp only
  convert a using 1
  simp only [Jetty.load,Jetty.line,Stern.Edge.weight,piece,j,div_eq_mul_inv,←inv_pow,
    map_mul,map_pow,map_one,map_ofNat]
  ring

end Slice

end Dune
