module

public import Tern.Chord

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
lemma Zip.signNeg (p:Zip r₀ (signed (-1) r₁) α β):
    row (fun s=>r₀ s+r₁ s) 3=β :=by
  have h:=(p.left.sub p.right).all
  have e:(fun t=>r₀ t-signed (-1) r₁ t)=ᶠ[atTop] (fun t=>r₀ t+r₁ t):=by
    filter_upwards with t
    simp only [signed,neg_one_mul,sub_neg_eq_add]
  rw [←row_congr h e,row_sub p.left.all p.right.all,p.diff]

def response (α β γ σ τ:ps):=3*τ^5*(β*γ+α*σ-5*α*β*τ^2*(α*γ+β*σ))
def changeW (α β γ σ τ:ps):=τ^3*σ-3*β*τ^5*(α*γ+β*σ)

namespace Twin
variable (p : Twin x y z w n r₀ r₁ Z W N c α β γ σ τ)
include p

lemma steps : Zip (step x y r₀ W) (signed (-1) (step z w r₁ W)) 0 0:=by
  have b:Read (signed (-1) (step z w r₁ W)) 0:=by
    unfold signed
    simpa only [mul_zero] using (Brine.fixed (-1)).mul p.right.diff
  refine (Zip.diag p.ray.along).factor one_ne_zero p.left.diff b
    ((Zip.zeroScale p.ray.side p.ray.extra (-1)).same (Filter.EventuallyEq.symm p.left.rise) ?_)
    (by ring)
  filter_upwards [p.right.rise] with t h
  unfold signed
  rw [←h];ring

lemma gradients (m:ℝ) :
    Zip (gradient x y r₀ W m) (signed (-1) (gradient z w r₁ W m))
      (pc m*(β*(3*α*τ^5))) (pc m*response α β γ σ τ) := by
  have v:=((p.first.b.mul p.chords).sub (p.steps.mul p.inv₁.cube)).scale m
  have b:=v.adjust (show _=pc m*(β*(3*α*τ^5)) by ring)
    (show _=pc m*response α β γ σ τ by unfold response;ring)
  apply b.same
  · filter_upwards with t
    simp only [gradient,pr,leg,Dune.slope,step,invL,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring
  filter_upwards with t
  simp only [signed,gradient,pr,leg,Dune.slope,step,invL,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring_nf
  simp only [p.first.sign,mul_one]
  ring

end Twin

lemma Pairing.effect (h:Pairing x y Z W N c α β γ σ)
    (b:Zip (invL x) (invL y) τ (-(τ^3)*(α*γ+β*σ))) :
    Zip (fun t=>W ⬝ᵥ leg 1 (x t)) (signed (-c) (fun t=>W ⬝ᵥ leg 1 (y t)))
      (τ^3*β) (changeW α β γ σ τ):=by
  apply (b.cube.mul h.b).adjust rfl (show _=changeW α β γ σ τ by unfold changeW;ring) |>.same
  · filter_upwards with t
    simp [leg,dotProduct_smul,pr,invL]
  filter_upwards with t
  simp only [leg,signed,pr,invL,dotProduct_smul,smul_eq_mul]
  ring

end Tern
