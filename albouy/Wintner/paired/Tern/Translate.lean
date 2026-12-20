module

public import Tern.Axis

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
lemma Zip.move (p:Zip r₀ (signed c r₁) α β)
    (s:Bare y₀ γ) (h:a=c*b ∨ γ=0):
    Zip (fun t=>r₀ t+a/t*y₀ t) (signed c (fun t=>r₁ t+b/t*y₀ t)) α β:=by
  have l:=Cubic.down s
  have x:=l.scalar a
  have y:=l.scalar (c*b)
  simp only [mul_zero] at x y
  have k:pc a * γ=pc (c*b)*γ:=by
    rcases h with e|e
    · rw [e]
    rw [e,mul_zero,mul_zero]
  have t:Zip (fun t=>a*(y₀ t/t)) (fun t=>c*b*(y₀ t/t)) 0 0:=
    ⟨x.start,y.start,x.next.trans (k.trans y.next.symm),x.last.trans y.last.symm,
      by rw [x.third,y.third,sub_zero]⟩
  apply ((p.add t).adjust (add_zero _) (add_zero _)).same <;>
    filter_upwards with t <;> (try unfold signed) <;> ring

lemma shifted_zero (h:Moved x z y a) (u:Bare (pr N x) 0) (v:Bare (pr N z) 0) :
    Bare (pr N y) 0:=by
  have r:=u.plus ((v.scale a).slide.relabel rfl (mul_zero _) rfl)
  refine (r.relabel (add_zero _)).congr ?_
  filter_upwards [h] with t ht
  simp only [pr,ht,dotProduct_add,dotProduct_smul,smul_eq_mul];ring

lemma Pairing.translate (s:Pairing x y Z W N c α β γ σ)
    (h:Moved x z x₀ a) (k:Moved y z x₁ b)
    (m:Bare (pr Z z) τ) (l:Bare (pr W z) 0) (r:Bare (pr N z) 0)
    (u:a=c*b) : Pairing x₀ x₁ Z W N c α β γ σ:=by
  refine ⟨s.sign,?_,?_,shifted_zero h s.n r,shifted_zero k s.m r⟩
  · apply (s.a.move m (.inl u)).same
    · filter_upwards [h] with t e
      simp only [pr,e,dotProduct_add,dotProduct_smul,smul_eq_mul]
    filter_upwards [k] with t e
    simp only [signed,pr,e,dotProduct_add,dotProduct_smul,smul_eq_mul]
  apply (s.b.move (a:=a) (b:=b) l (.inr rfl)).same
  · filter_upwards [h] with t e
    simp only [pr,e,dotProduct_add,dotProduct_smul,smul_eq_mul]
  filter_upwards [k] with t e
  simp only [signed,pr,e,dotProduct_add,dotProduct_smul,smul_eq_mul]

end Tern
