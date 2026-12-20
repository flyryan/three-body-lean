module

public import Dune.Sight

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
variable {f₀ : ℝ→V ℝ}
variable {N₁ : V ℝ}
namespace Look
variable (p:Look c z w f₀ f Z W N A)
include p

lemma pressure (L:V ℝ) : All (outer z f Z L) := fun n=>
  ((Skiff.fixed n L).dot (p.feedback n)).div (p.scaled_grid n) p.scaled_limit (pow_pos p.positive 2).ne'

lemma momentum : All (fun s=>s^3*Quay.ang (twig c z w f Z W N) s) := by
  have y:=arm_grid p.toDuo p.toBinary.toCompass p.toBinary.regular p.feedback
  intro n
  have e:=(Skiff.fixed n N).dot (y n)
  refine (e.div ((p.scaled_grid n).pow 2) (p.scaled_limit.pow 2)
    (pow_pos (pow_pos p.positive 2) 2).ne').congr ?_
  filter_upwards [p.scaled_ne,eventually_gt_atTop (0:ℝ)] with s r h
  have u:coord z Z s≠0:=fun b=>r (by rw [scaled,b,zero_div])
  dsimp only [Quay.ang,Quay.tilt,Quay.radial,twig]
  rw [arm,Ferry.momentum,dotProduct_smul,←p.toView.cross,cross_dot_cross]
  simp only [scaled,rate,coord,smul_eq_mul] at *
  field_simp

lemma velocity : Read (fun s=>Z ⬝ᵥ speed z w s) (pc (√(2*c))) := by
  have h : Tops (speed z w) (constV (√(2*c) • Z)):=p.toBinary.drift
  have t:=project h Z
  rwa [dotProduct_smul,p.toView.line,smul_eq_mul,mul_one] at t

lemma position : ∀ᶠ s in atTop,
    (Skiff.unit z s^3*(Z ⬝ᵥ axis z s))*Quay.radial (twig c z w f Z W N) s=
      Z ⬝ᵥ speed z w s := by
  filter_upwards [p.scaled_ne,scaled_axis p.toDuo Z,eventually_gt_atTop (0:ℝ)] with s r e a
  change _*(rate w Z s/scaled z Z s)=_
  rw [pow_succ,mul_right_comm (_^2),←e,←mul_div_assoc,mul_assoc,mul_div_cancel_left₀ _ r]
  rw [Skiff.unit,rate,coord,speed,Harbor.drift,dotProduct_smul,smul_eq_mul];field_simp

end Look

end Dune
