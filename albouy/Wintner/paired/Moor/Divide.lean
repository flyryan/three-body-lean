module

public import Moor.Wake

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
lemma Triple.relabel (a:Triple r₀ α β γ) (vα:α=σ) (vβ:β=κ) (vγ:γ=χ):
    Triple r₀ σ κ χ := vα ▸ vβ ▸ vγ ▸ a

lemma Bare.relabel (a:Bare r₀ α) (vα:α=σ):Bare r₀ σ:= vα ▸ a

lemma Bare.remove (u:Bare r₀ γ) (vγ:γ≠0) (b:Read r₁ α)
    (e:Triple y₀ (γ*α) (γ*β) (γ*σ))
    (eq:∀ᶠ s in atTop,r₀ s*r₁ s=y₀ s):Triple r₁ α β σ:=by
  have k:=(u.mul (Triple.mk b rfl rfl)).congr eq
  simp only [zero_mul,add_zero] at k
  exact ⟨b,mul_left_cancel₀ vγ (k.next.symm.trans e.next),
    mul_left_cancel₀ vγ (k.last.symm.trans e.last)⟩

lemma Bare.quotient (u:Bare r₀ γ) (vγ:cc γ≠0) (e:Triple y₀ α β σ)
    (eq:∀ᶠ s in atTop,r₀ s*r₁ s=y₀ s):
    ∃ b₁ b₂ b₃:ps,Triple r₁ b₁ b₂ b₃ ∧ γ*b₁=α ∧ γ*b₂=β ∧ γ*b₃=σ:=by
  obtain ⟨b,h,a⟩:=Quay.solve u.start vγ e.start eq
  have k:=(u.mul (Triple.mk h rfl rfl)).congr eq
  simp only [zero_mul,add_zero] at k
  exact ⟨b,_,_,⟨h,rfl,rfl⟩,a,k.next.symm.trans e.next,k.last.symm.trans e.last⟩

lemma Bare.kill (u:Bare r₀ 0) (a:All y₀):Bare (fun s=>r₀ s*y₀ s) 0:=by
  simpa only [zero_mul,add_zero] using u.mul (Triple.mk (head a) rfl rfl)
lemma Bare.right (u:Bare r₀ 0) (a:All y₀):Bare (fun s=>y₀ s*r₀ s) 0:=by
  simpa only [mul_zero,add_zero] using (Triple.mk (head a) rfl rfl).mul u

lemma clear_tilt (p:Look c z w f₀ f Z W N A) : Bare (Quay.tilt (twig c z w f Z W N)) 0:=by
  apply (bright p).remove (solid_ne p) p.tilt (y₀:=scaled z W)
  · simpa only [dotProduct_comm W Z,p.toView.flat,map_zero,mul_zero] using scaled_basic p W
  filter_upwards [p.scaled_ne] with s v
  exact mul_div_cancel₀ _ v

end Moor
