module

public import Tern.Zip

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
namespace Zip

lemma square (p:Zip r₀ r₁ α β) :
    Zip (fun s=>r₀ s^2) (fun s=>r₁ s^2) (α^2) (2*α*β) := by
  simpa only [sq] using (p.mul p).adjust rfl (show α*β+β*α=2*α*β by ring)

lemma cube (p:Zip r₀ r₁ α β) :
    Zip (fun s=>r₀ s^3) (fun s=>r₁ s^3) (α^3) (3*α^2*β) := by
  simp only [show (3:ℕ)=2+1 from rfl,pow_succ _ 2]
  exact (p.square.mul p).adjust rfl (by ring)

lemma factor (p:Zip r₀ r₁ α β) (ha:α≠0) (a:Read y₀ γ) (b:Read y₁ γ)
    (h:Zip (fun s=>r₀ s*y₀ s) (fun s=>r₁ s*y₁ s) κ τ)
    (e:α*σ+β*γ=τ) : Zip y₀ y₁ γ σ := by
  have h₁:=h.next
  rw [row₁ p.left.all a.all,row₁ p.right.all b.all,row_base p.left,row_base p.right,
     row_base a,row_base b,p.next] at h₁
  have eq₁:=mul_left_cancel₀ ha (add_right_cancel h₁)
  have h₂:=h.last
  rw [row₂ p.left.all a.all,row₂ p.right.all b.all,row_base p.left,row_base p.right,
     row_base a,row_base b,p.next,p.last,eq₁] at h₂
  have eq₂:=mul_left_cancel₀ ha (add_right_cancel (add_right_cancel h₂))
  refine ⟨a,b,eq₁,eq₂,?_⟩
  have h₃:=h.diff
  rw [row₃ p.left.all a.all,row₃ p.right.all b.all,row_base p.left,row_base p.right,
    row_base a,row_base b,p.next,p.last,eq₁,eq₂] at h₃
  apply mul_left_cancel₀ ha
  linear_combination h₃ - e - γ * p.diff

lemma root (a:Read y₀ γ) (b:Read y₁ γ) (hc:γ≠0)
    (h:Zip (fun s=>y₀ s^2) (fun s=>y₁ s^2) κ (2*γ*τ)) : Zip y₀ y₁ γ τ := by
  simp only [sq] at h
  have hc' : 2*γ≠0:=mul_ne_zero Moor.two_ne hc
  have h₁:=h.next
  rw [row₁ a.all a.all,row₁ b.all b.all,row_base a,row_base b] at h₁
  have eq₁ : row y₀ 1=row y₁ 1:=by
    apply mul_left_cancel₀ hc'
    linear_combination h₁
  have h₂:=h.last
  rw [row₂ a.all a.all,row₂ b.all b.all,row_base a,row_base b,eq₁] at h₂
  have eq₂ : row y₀ 2=row y₁ 2:=by
    apply mul_left_cancel₀ hc'
    linear_combination h₂
  refine ⟨a,b,eq₁,eq₂,?_⟩
  have h₃:=h.diff
  rw [row₃ a.all a.all,row₃ b.all b.all,row_base a,row_base b,eq₁,eq₂] at h₃
  apply mul_left_cancel₀ hc'
  linear_combination h₃

lemma inverse (p:Zip r₀ r₁ α (2*β)) (e:α*γ^2=1)
    (a:Read y₀ γ) (b:Read y₁ γ)
    (ha:∀ᶠ s in atTop,r₀ s*y₀ s^2=1) (hb:∀ᶠ s in atTop,r₁ s*y₁ s^2=1) :
    Zip y₀ y₁ γ (-(γ^3)*β) := by
  have an : α≠0:=by rintro rfl; simp at e
  have cn : γ≠0:=by rintro rfl; simp at e
  have c:= (Zip.const 1).same (y₀:=fun s=>r₀ s*y₀ s^2) (y₁:=fun s=>r₁ s*y₁ s^2)
    (Filter.EventuallyEq.symm ha) (Filter.EventuallyEq.symm hb)
  apply root a b cn (κ:=γ*γ)
  simp only [sq] at c ⊢
  apply p.factor an (a.mul a) (b.mul b) c
  linear_combination (-2*β*γ^2) * e

end Zip

end Tern
