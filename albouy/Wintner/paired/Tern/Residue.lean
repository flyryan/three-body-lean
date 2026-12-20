module

public import Tern.Coupling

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

lemma pole_swap (x:Pole O n α u₁) (y:α=β) (z:u₁=u₂):Pole O n β u₂:=y ▸ z ▸ x

lemma beta_power {e:Stern.Edge} (O:Spot Ω e.path) (n:ℕ) :
    Pole O n (beta e^n) (O.ext e.r⁻¹^n):=by
  rw [Moor.beta,mul_pow]
  simpa only [mul_one] using (O.same n).times ((Jetty.Clear.fixed e.r⁻¹).pow n)

lemma weak_power (O:Spot Ω w₀) (h:Safe e) (n:ℕ) (u:0<n) :
    ∃ z:Ω,Pole O n (beta e^n) z:=by
  obtain ⟨z,r⟩:=O.weak h u
  rw [Moor.beta,mul_pow]
  exact ⟨_,r.times ((Jetty.Clear.fixed e.r⁻¹).pow n)⟩

lemma leading_response (p:Ev O α u₁) (q:Ev O β u₂) (x:Ev O γ u₃) (y:Ev O σ u₄)
    (f:Pole O 5 (τ^5) u₅) (l:Pole O 7 (τ^7) u₆) :
    Pole O 7 (response α β γ σ τ) (-(15*u₁*u₂*(u₁*u₃+u₂*u₄)*u₆)):=by
  have i:=f.times ((Jetty.Clear.nat O 3).mul ((q.mul x).add (p.mul y)))
  have k:=l.times ((((Jetty.Clear.nat O 15).mul p).mul q).mul ((p.mul x).add (q.mul y)))
  refine pole_swap ((i.raise (by decide : 5<7)).sub k) ?_ ?_
  · unfold response
    push_cast
    ring
  push_cast
  ring

lemma weaker_change (p:Ev O α u₁) (q:Ev O β u₂) (x:Ev O γ u₃) (y:Ev O σ u₄)
    (l:Pole O 3 (τ^3) u₅) (f:Pole O 5 (τ^5) u₆) :
    ∃ z:Ω, Pole O 5 (changeW α β γ σ τ) z:=by
  have k:=f.times (((Jetty.Clear.nat O 3).mul q).mul ((p.mul x).add (q.mul y)))
  refine ⟨_,pole_swap (((l.times y).raise (by decide : 3<5)).sub k) ?_ rfl⟩
  unfold changeW
  push_cast
  ring

end Tern
