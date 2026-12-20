module

public import Tern.Residue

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

/-- The angular acceleration need only have a pole of order at most five.
No disjointness from the third edge's denominator is assumed. -/
lemma load_pole (p:Ev O α u₁) (q:Ev O β u₂) (x:Pole O 3 (κ^3) u₃)
    (y:Pole O 3 (τ^3) u₄) (v:Pole O 5 σ u₅) (M m c:ℝ):
    (∃ z:Ω,Pole O 3 (loadBase M m c α κ τ) z) ∧
    (∃ z:Ω,Pole O 5 (loadStep M m c β κ σ) z):=by
  have i:=Jetty.Clear.fixed (P:=O) m
  have j:=Jetty.Clear.fixed (P:=O) c
  have h:=Jetty.Clear.fixed (P:=O) M
  constructor
  · have f:=(x.times ((j.mul p).sub p)).times i
    have b:=y.times p
    have e:=f.sub ((b.times (Jetty.Clear.fixed (M+m))).add ((b.times j).times i))
    refine ⟨_,pole_swap e ?_ rfl⟩
    unfold loadBase
    ring
  have f:=(x.times (((Jetty.Clear.one O).add j).mul q).neg).times i
  have w:=v.times (h.add (((Jetty.Clear.one O).sub j).mul i))
  refine ⟨_,pole_swap ((f.raise (by decide : 3<5)).sub w) ?_ rfl⟩
  unfold loadStep
  ring

lemma factor_clear (O:Spot Ω w₀) (d:orient e e₁≠0) (J U:ℝ):
    ∃ z:Ω,z≠0 ∧ Ev O (factor e e₁ J U) z:=by
  refine ⟨_,?_,((Jetty.Clear.fixed (orient e e₁)).mul
    (Jetty.Clear.line O 1 J)).mul (Jetty.Clear.line O 1 U)⟩
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff O.ext O.ext.injective).mpr d)
    (O.lin_ne (fun h=>one_ne_zero h.1))) (O.lin_ne (fun h=>one_ne_zero h.1))

lemma angle_pole (p:Ev O α u₁) (q:Ev O β u₂) (x:Ev O γ u₃) (y:Ev O σ u₄)
    (l:Pole O 3 (κ^3) u₅) (r:Pole O 3 (τ^3) u₆) (f:Pole O 5 (τ^5) u₇)
    (d:orient e e₁≠0)
    (h:factor e e₁ J U₀*χ=pc c*
      (β*loadStep M a c σ κ (changeW α β γ σ τ) - loadBase M a c β κ τ*σ)):
    ∃ z:Ω,Pole O 5 χ z:=by
  obtain ⟨_,b⟩:=weaker_change p q x y r f
  obtain ⟨⟨_,u⟩,⟨_,v⟩⟩:=load_pole q y l r b M a c
  obtain ⟨z,k,w⟩:=factor_clear O d J U₀
  have g:=((v.times q).sub ((u.times y).raise (by decide : 3<5))).times (Jetty.Clear.fixed c)
  exact ⟨_,g.over w k (by rw [h,mul_comm σ])⟩

end Tern
