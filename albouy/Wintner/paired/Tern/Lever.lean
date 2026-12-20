module

public import Tern.Tide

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
/-- For a reflected pair the signed force determinant first contributes
at row three, so it only needs the leading denominator. -/
lemma Zip.quotient (p:Zip r₀ r₁ α β) (b:Read l γ) (e:γ≠0) (w:All y₀)
    (f:(fun t=>l t*y₀ t)=ᶠ[atTop] (fun t=>r₀ t-r₁ t)):
    Erased y₀ 3 ∧ γ*row y₀ 3=β:=by
  have x:∀ k,Erased y₀ k → γ*row y₀ k=row r₀ k-row r₁ k:=by
    intro k h
    rw [←row_base b,←h.lower w b.all,←row_sub p.left.all p.right.all]
    exact row_congr (b.mul (Classical.choose_spec w.read) |>.all) f _
  have u:=x 0 (Erased.any y₀)
  rw [row_base p.left,row_base p.right,sub_self] at u
  have h:=Erased.one ((mul_eq_zero.mp u).resolve_left e)
  have v:=x 1 h
  rw [p.next,sub_self] at v
  have h₁:=h.add ((mul_eq_zero.mp v).resolve_left e)
  have z:=x 2 h₁
  rw [p.last,sub_self] at z
  have h₂:=h₁.add ((mul_eq_zero.mp z).resolve_left e)
  exact ⟨h₂,(x 3 h₂).trans p.diff⟩

lemma Zip.wedge (p:Zip r₀ (signed c r₁) α β)
    (x:Zip y₀ (signed c y₁) γ σ) (h:c^2=1):
    Zip (fun s=>r₀ s*y₁ s) (fun s=>y₀ s*r₁ s)
      (α*(pc c*γ)) (pc c*(γ*β-α*σ)):=by
  refine ((p.mul (x.opposite h)).adjust rfl (by ring)).same .rfl ?_
  filter_upwards with t
  unfold signed
  linear_combination (y₀ t*r₁ t)*h

open Quay
lemma wedge_rate (r:Chart X₁ X₂ e e₁ J U₀ t)
    (h:c^2=1) (p:Zip X₁.Q (signed c X₂.Q) α β) (x:Zip X₁.y (signed c X₂.y) γ σ):
    Erased (rate X₁ X₂).c 3 ∧
      factor e e₁ J U₀*row (rate X₁ X₂).c 3=pc c*(γ*β-α*σ):=by
  obtain ⟨_,a,_⟩:=r.rate_c
  have b:factor e e₁ J U₀≠0:=by
    intro y
    exact factor_nonzero r.apart J U₀ (by rw [y,map_zero])
  apply (p.wedge x h).quotient r.det_read b a.all
  filter_upwards [r.valid] with s k
  change det X₁ X₂ s*((X₁.Q s*X₂.y s-X₁.y s*X₂.Q s)/det X₁ X₂ s)=_
  rw [mul_div_cancel₀ _ k]

lemma torque (p:Cove.Platform X₁ X₂ X₃ e e₁ J U₀ t h) (z:row (tilt X₃) 3=0) :
    row (twist (rate X₁ X₂) X₃) 3=row (rate X₁ X₂).c 3:=by
  obtain ⟨a,b,d⟩:=p.chart.rate_basis
  obtain ⟨_,y⟩:=a.read
  obtain ⟨_,w,_⟩:=p.chart.rate_c
  have f:=(front_read y b p.term.tilt).all
  have v:=(p.mild.right d).all
  have l:=(p.mild.right f).all
  have e:(twist (rate X₁ X₂) X₃)=(fun s=>(rate X₁ X₂).c s+
      (rate X₁ X₂).d s*tilt X₃ s-front (rate X₁ X₂) X₃ s*tilt X₃ s):=rfl
  rw [e,row_sub (w.add (Classical.choose_spec v.read)).all l,row_add w.all v,(flat_product p.mild z d).1,
    (flat_product p.mild z f).1,add_zero,sub_zero]

end Tern
