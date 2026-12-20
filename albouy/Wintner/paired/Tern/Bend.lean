module

public import Tern.Mixed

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

/-- Equality of two projected acceleration records and the shifted plane equation. -/
structure Shifted (e f:Stern.Edge) (M c h j u a b:ℝ) (κ χ:ps) : Prop where
  law : Cove.Reply 3 h j u (pc e.m*response (along e) (Moor.side e) (pc a) (pc b) (beta e)) χ
  turn : factor e f j u*χ=pc (-c)*
    (Moor.side e*loadStep M e.m (-c) (pc b) κ
       (changeW (along e) (Moor.side e) (pc a) (pc b) (beta e))-
       loadBase M e.m (-c) (Moor.side e) κ (beta e)*pc b)

/-- With distinct stretches a complex root reads off both horizontal offsets. -/
lemma Shifted.mixed (p:Shifted e e₁ M c h J U₀ a b (beta e₂) χ)
    (g:e.Good) (x:e.a≠0) (y:e.b≠0) (d:e.det≠0) (r:orient e e₁≠0)
    (v:Safe e) (w:Safe e₂):a=0 ∧ b=0:=by
  obtain ⟨Ω,F,⟨O⟩⟩:=get_spot (g.mixing.mpr d) v
  obtain ⟨_,f⟩:=weak_power O w 3 (by decide)
  obtain ⟨_,i⟩:=angle_pole (Jetty.Clear.line O e.a e.x) (Jetty.Clear.line O e.b e.y)
    (Jetty.Clear.fixed a) (Jetty.Clear.fixed b) f (beta_power O 3) (beta_power O 5) r p.turn
  exact lead_zero O p.law g d x y i

end Tern
