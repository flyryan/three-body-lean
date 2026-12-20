module

public import Tern.Lower

@[expose] public section
noncomputable section
namespace Tern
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
variable {f₀ : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
open Quay
variable {Ω:Type} [Field Ω] {w₀:Horizon.Profile} {O:Spot Ω w₀}
  {u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈:Ω} {n:ℕ}
local notation "Ev" => Jetty.Clear

lemma spot_pair (O:Spot Ω w₀) (d:e.det≠0)
    (k:O.lin e.a e.x*O.ext a+O.lin e.b e.y*O.ext b=0):a=0 ∧ b=0:=by
  have h:=O.linear (e.a*a+e.b*b) (e.x*a+e.y*b) (by
    rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul]
    unfold Spot.lin at k
    linear_combination k)
  unfold Stern.Edge.det at d
  constructor
  · apply (mul_eq_zero.mp (show (e.a*e.y-e.b*e.x)*a=0 from by
      linear_combination e.y*h.1-e.b*h.2)).resolve_left d
  apply (mul_eq_zero.mp (show (e.a*e.y-e.b*e.x)*b=0 from by
    linear_combination e.a*h.2-e.x*h.1)).resolve_left d

lemma lead_zero (O:Spot Ω e.path)
    (p:Cove.Reply 3 h J U₀ (pc e.m*response (along e) (Moor.side e) (pc a) (pc b) (beta e)) χ)
    (g:e.Good) (t:e.det≠0) (hp:e.a≠0) (hq:e.b≠0)
    (f:Pole O 5 χ u₁) : a=0 ∧ b=0:=by
  obtain ⟨A,B,C,P,Q,x,y,z,k⟩:=p
  have nice:=leading_response (Jetty.Clear.line O e.a e.x) (Jetty.Clear.line O e.b e.y)
    (Jetty.Clear.fixed a) (Jetty.Clear.fixed b) (beta_power O 5) (beta_power O 7)
  have j:=angle_zero k x y z (nice.times (Jetty.Clear.fixed e.m)) f
  have := O.charzero
  have hx:O.lin e.a e.x≠0:=O.lin_ne (fun r=>hp r.1)
  have hy:O.lin e.b e.y≠0:=O.lin_ne (fun r=>hq r.1)
  have hr:O.ext e.r⁻¹≠0:=(map_ne_zero_iff O.ext O.ext.injective).2 (inv_ne_zero g.length.ne')
  have hm:O.ext e.m≠0:=(map_ne_zero_iff O.ext O.ext.injective).2 g.mass.ne'
  have v:=neg_eq_zero.mp ((mul_eq_zero.mp j).resolve_left hm)
  apply spot_pair O t
  exact (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (pow_ne_zero _ hr))).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)

end Tern
