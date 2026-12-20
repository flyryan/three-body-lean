module

public import Moor.Ripple

@[expose] public section
noncomputable section
namespace Moor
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
structure Two (x y:ℝ→V ℝ) (W:V ℝ) (a b:ℝ) (α β γ σ:ps) : Prop where
  total : a+b=1
  waves : ∃ χ,Wave x W α β γ σ χ (-a) ∧ Wave y W α β γ σ χ b
def meanLeg (x y:ℝ→V ℝ) (W:V ℝ) (a b:ℝ) (s:ℝ) :=
  b*(W ⬝ᵥ leg 1 (x s))+a*(W ⬝ᵥ leg 1 (y s))

namespace Two
variable (t₁:Two x y W a b α β γ σ)
include t₁

lemma average : Triple (meanLeg x y W a b) (σ^3*β) 0
    (pc (a*b)*γ^2*swell σ α β):=by
  obtain ⟨χ,u,v⟩:=t₁.waves
  have e:pc a+pc b=1:=by rw [←map_add,t₁.total,map_one]
  have h:=((u 1).toTriple.times b).add ((v 1).toTriple.times a)
  simp only [map_one,one_mul,map_neg] at h
  rw [map_mul]
  convert h using 1
  · rfl
  · linear_combination -(σ^3*β)*e
  · ring
  linear_combination -pc a*pc b*γ^2*swell σ α β*e

lemma subtract (c:ℝ):
    Cubic (fun s=>W ⬝ᵥ (leg c (x s)-leg c (y s))) 0
      (γ*(-pc c*ripple σ α β)) (γ*(pc (c*(a-b))*γ*swell σ α β))
      (γ*(-pc (c*(a^3+b^3))*γ^2*plume σ α β)):=by
  obtain ⟨χ,u,v⟩:=t₁.waves
  have e:pc a+pc b=1:=by rw [←map_add,t₁.total,map_one]
  have h:=(u c).minus (v c)
  simp only [map_neg,sub_self] at h
  simp only [map_mul,map_add,map_sub,map_pow,dotProduct_sub]
  convert h using 1
  · linear_combination pc c*γ*ripple σ α β*e
  · linear_combination -pc c*(pc a-pc b)*γ^2*swell σ α β*e
  ring
end Two

end Moor
