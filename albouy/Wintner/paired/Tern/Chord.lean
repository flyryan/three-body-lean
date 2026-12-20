module

public import Tern.Section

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
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
/-- The two reflected segments have matched reciprocal lengths and
    matched third offsets at their corresponding tips. -/
structure Twin (x y z w n:ℝ→V ℝ) (r₀ r₁:ℝ→ℝ) (Z W N:V ℝ) (c:ℝ)
    (α β γ σ τ:ps):Prop where
  basis : View Z W N
  ray : Steady n Z W N
  left : Segment x y n r₀ Z W α τ
  right : Segment z w n r₁ Z W (pc c*α) τ
  square : (α^2+β^2)*τ^2=1
  first : Pairing x z Z W N c α β γ σ
  second : Pairing y w Z W N c α β γ σ

namespace Twin
variable (p : Twin x y z w n r₀ r₁ Z W N c α β γ σ τ)
include p

lemma inv₀ : Zip (invL x) (invL z) τ (-(τ^3)*(α*γ+β*σ)) :=
  p.first.inverse p.basis p.square p.left.a p.right.a p.left.ax p.right.ax

lemma inv₁ : Zip (invL y) (invL w) τ (-(τ^3)*(α*γ+β*σ)) :=
  p.second.inverse p.basis p.square p.left.b p.right.b p.left.by_ p.right.by_

lemma front : Zip (lead x y n Z) (lead z w n Z)
    (2*τ) (-2*τ^3*(α*γ+β*σ)):=by
  exact ((p.inv₀.add p.inv₁).mul (Zip.diag p.ray.along)).adjust (by ring) (by ring)

lemma caps : Zip (cap x y n) (signed c (cap z w n))
    (6*α*τ^6) (6*γ*τ^6-36*α*τ^8*(α*γ+β*σ)):=by
  have l:=p.first.axis p.basis p.ray
  have r:=p.second.axis p.basis p.ray
  have a:=p.inv₀
  have b:=p.inv₁
  have g:=((l.add r).mul (a.square.mul b.square)).mul
    ((a.square.add (a.mul b)).add b.square)
  refine (g.adjust (show _=6*α*τ^6 by ring)
    (show _=6*γ*τ^6-36*α*τ^8*(α*γ+β*σ) by ring)).same .rfl ?_
  filter_upwards with t
  unfold signed cap
  ring

lemma chords : Zip (Dune.slope x y r₀) (signed c (Dune.slope z w r₁))
    (3*α*τ^5) (3*τ^5*(γ-5*α*τ^2*(α*γ+β*σ))) :=by
  have zt:τ≠0:=by
    rintro rfl
    have h:=p.square
    simp at h
  have hc:pc c^2=1:=by rw [←map_pow,p.first.sign,map_one]
  have a:= (Brine.fixed c).mul p.right.base
  rw [show pc c*(3*(pc c*α)*τ^5)=3*α*τ^5 by linear_combination 3*α*τ^5*hc] at a
  refine p.front.factor (mul_ne_zero Moor.two_ne zt) p.left.base a
    (p.caps.same (Filter.EventuallyEq.symm p.left.size) ?_) (by ring)
  filter_upwards [p.right.size] with t h
  unfold signed
  rw [←h];ring

end Twin

end Tern
