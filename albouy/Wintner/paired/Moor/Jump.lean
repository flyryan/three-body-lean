module

public import Moor.Two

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
lemma divided {l:ℝ→ℝ} (m₀:All y₀)
    (m₁:Bare r₀ γ) (ng:γ≠0)
    (p:Cubic l 0 (γ*α) (γ*β) (γ*σ))
    (v:∀ᶠ s in atTop,r₀ s*y₀ s/s=l s):Triple y₀ α β σ:=by
  have h:=Cubic.down (m₁.mul (Triple.mk (head m₀) rfl rfl))
  simp only [zero_mul,add_zero] at h
  obtain ⟨_,i,j,k⟩:=h.agree p v
  have z:=mul_left_cancel₀ ng i
  exact ⟨z ▸ head m₀,mul_left_cancel₀ ng j,mul_left_cancel₀ ng k⟩

lemma Two.jump (p:Two x y W a b α β γ σ) (b₀:Bare r₀ γ)
    (ng:γ≠0) (nr:∀ᶠ s in atTop,r₀ s≠0) (m₀:All (gradient x y r₀ W c)):
    Triple (gradient x y r₀ W c) (-pc c*ripple σ α β)
      (pc (c*(a-b))*γ*swell σ α β)
      (-pc (c*(a^3+b^3))*γ^2*plume σ α β):=by
  refine divided m₀ b₀ ng (p.subtract c) ?_
  filter_upwards [nr,eventually_gt_atTop 0] with s h₁ h₂
  unfold gradient
  field_simp

end Moor
