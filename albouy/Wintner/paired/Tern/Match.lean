module

public import Tern.Leg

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
def changeZ (α β γ σ τ:ps):=τ^3*γ-3*α*τ^5*(α*γ+β*σ)

lemma Pairing.effectZ (h:Pairing x y Z W N c α β γ σ)
    (b:Zip (invL x) (invL y) τ (-(τ^3)*(α*γ+β*σ))) :
    Zip (fun t=>Z ⬝ᵥ leg 1 (x t)) (signed c (fun t=>Z ⬝ᵥ leg 1 (y t)))
      (τ^3*α) (changeZ α β γ σ τ):=by
  apply (b.cube.mul h.a).adjust rfl (show _=changeZ α β γ σ τ by unfold changeZ;ring) |>.same
  · filter_upwards with t
    simp [leg,dotProduct_smul,pr,invL]
  filter_upwards with t
  simp only [leg,signed,pr,invL,dotProduct_smul,smul_eq_mul]
  ring

lemma Twin.mixZ (p:Twin x y z w n r₀ r₁ Z W N c α β γ σ τ)
    (e:a+b=1) :
    Zip (meanLeg x y Z a b) (signed c (meanLeg z w Z a b))
      (τ^3*α) (changeZ α β γ σ τ):=by
  have h:pc b+pc a=1:=by rw [←map_add,add_comm,e,map_one]
  have t:= ((p.first.effectZ p.inv₀).scale b).add ((p.second.effectZ p.inv₁).scale a)
  refine (t.adjust ?_ ?_).same .rfl ?_
  · rw [←add_mul,h,one_mul]
  · rw [←add_mul,h,one_mul]
  filter_upwards with t
  unfold signed meanLeg
  ring

structure Match (x y z w:ℝ→V ℝ) (r₀:ℝ→ℝ) (Z W:V ℝ) (a b c m:ℝ)
    (α β γ σ τ:ps) : Prop where
  axial : Zip (meanLeg x y Z a b) (signed c (meanLeg z w Z a b)) (τ^3*α) (changeZ α β γ σ τ)
  lateral : Zip (meanLeg x y W a b) (signed (-c) (meanLeg z w W a b)) (τ^3*β) (changeW α β γ σ τ)
  tide : Zip (gradient x y r₀ W m) (signed (-1) (gradient z w r₀ W m))
      (pc m*(β*(3*α*τ^5))) (pc m*response α β γ σ τ)

lemma Twin.align (p:Twin x y z w n r₀ r₀ Z W N c α β γ σ τ)
    (h:a+b=1) (m:ℝ):Match x y z w r₀ Z W a b c m α β γ σ τ:=
  ⟨p.mixZ h,p.mix h,p.gradients m⟩

lemma Twin.back (p:Twin x y w z n r₀ (fun t=> -r₀ t) Z W N c α β γ σ τ)
    (h:a+b=1) (e:a=b) (m:ℝ):Match x y z w r₀ Z W a b c m α β γ σ τ:=by
  have z₀:=p.mixZ h
  have z₁:=p.mix h
  have z₂:=p.gradients m
  rw [mean_swap (x:=w) (y:=z) e] at z₀ z₁
  rw [←mirror (x:=z) (y:=w)] at z₂
  exact ⟨z₀,z₁,z₂⟩

end Tern
