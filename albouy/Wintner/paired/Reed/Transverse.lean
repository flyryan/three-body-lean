module

public import Reed.Macro

@[expose] public section
noncomputable section
namespace Reed
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
def wave (a:ℝ) (e g₀:Stern.Edge):ps :=
  Jetty.line 1 a*(load e.path e.weight e.a e.x+load g₀.path g₀.weight g₀.a g₀.x)

omit [Fintype ι] in
lemma wave_form (h:Stern.Stretch a a 0 e) (k:Stern.Stretch a a 0 g₀)
    (b:Branch (circle a) (denom (circle a)) (factor a)) :
    wave a e g₀=pc (e.weight*e.a+g₀.weight*g₀.a)*factor a^3:=by
  have q:=square_scale a b
  simp only [wave,Jetty.load,path_eq h,path_eq k,h.shift,k.shift,zero_mul,add_zero,
    line_scale,map_add,map_mul]
  change Jetty.line 1 a*(pc e.weight*(pc e.a*Jetty.line 1 a)*factor a^5+
    pc g₀.weight*(pc g₀.a*Jetty.line 1 a)*factor a^5)=_
  linear_combination (pc e.weight*pc e.a+pc g₀.weight*pc g₀.a)*factor a^3*
    (Jetty.line 1 a*factor a+1)*q

lemma cubic (b:Branch (circle a) (denom (circle a)) (factor a)) :
    Ray (factor a) 1 a:=by
  simpa only [Ray,Jetty.line,map_one] using square_scale a b

lemma dc_cube (A:ps) : dc (A^3)=3*cc A^2*dc A:=by
  rw [pow_succ,dc_mul,dc_square,map_pow];ring

omit [Fintype ι] in
lemma wave_test (h:Stern.Stretch a a 0 e) (k:Stern.Stretch a a 0 g₀)
    (b:Branch (circle a) (denom (circle a)) (factor a)) :
    cc (wave a e g₀)=e.weight*e.a+g₀.weight*g₀.a ∧
      dc (wave a e g₀)= -3*a*cc (wave a e g₀) := by
  obtain ⟨z,w⟩:=ray_coeff (cubic b)
  rw [wave_form h k b,dc_mul,dc_C,map_mul,PowerSeries.constantCoeff_C,dc_cube,map_pow,z,w]
  constructor <;> ring

end Reed
