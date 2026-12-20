module

public import Tern.Links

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

lemma Flip.cancellation (g:Flip a b c e e₁) : T₀ e+T₀ e₁=0 :=by
  have h:(pc c)^2=1:=by rw [←map_pow,g.sign,map_one]
  rw [T₀,T₀,g.mass,g.beta_eq,g.along_eq,g.side_eq,ripple,ripple,map_neg]
  linear_combination -3*pc e₁.m*beta e₁^5*along e₁*Moor.side e₁*h

lemma still (r:Cove.Site X₁ X₂ X₃ e e₁ J U₀ t h a b M γ)
    (g:Flip a b c e e₁):row (tilt X₃) 3=0:=
  stable_tilt r.joined.inner r.term r.mild ((row_base r.joint.start).trans g.cancellation)

lemma Zip.cancel (p:Zip r₀ (signed (-1) r₁) α β):
    Bare (fun t=>r₀ t+r₁ t) 0:=by
  have u:Bare (fun t=>r₀ t-signed (-1) r₁ t) 0:=by
    refine ⟨by simpa only [sub_self] using p.left.sub p.right,?_,?_⟩
    · rw [row_sub p.left.all p.right.all,p.next,sub_self]
    rw [row_sub p.left.all p.right.all,p.last,sub_self]
  apply u.congr
  filter_upwards with s
  simp only [signed,neg_one_mul,sub_neg_eq_add]

lemma stage_tide (d:Quad u o i j k) (w:StudyView m u o i q v Z W N A)
    (z:row (tilt (inner m u o i q v Z W N)) 3=0)
    (e:m j=m k)
    (p:Match (Skiff.gap q i j) (Skiff.gap q o j) (Skiff.gap q i k) (Skiff.gap q o k)
      (scaled (Harbor.edge q o i) Z) Z W (share m o i) (share m i o) c (m j) α β γ σ τ):
    let F:=tide (inner m u o i q v Z W N)
    Erased F 3 ∧ row F 3=pc (m j)*response α β γ σ τ:=by
  have l:Zip (source m o i j q Z W) (signed (-1) (source m o i k q Z W))
      (pc (m j)*(β*(3*α*τ^5))) (pc (m j)*response α β γ σ τ):=by
    unfold source
    rw [←e]
    exact p.tide
  have e₁:=sum_sources d m q Z W
  have u₁:=l.cancel.congr e₁
  have r:=clear_tilt w
  have v₀:=w.pressure Z
  have b:=u₁.sub (r.kill v₀)
  simp only [sub_zero] at b
  refine ⟨erase b,?_⟩
  change row (fun s=>outer (Harbor.edge q o i) (surround m u o i q) Z W s-
      tilt (inner m u o i q v Z W N) s * outer (Harbor.edge q o i) (surround m u o i q) Z Z s) 3=_
  unfold Dune.inner
  rw [row_sub u₁.all (r.start.mul (Classical.choose_spec v₀.read)).all,
    (flat_product r z v₀).2,sub_zero,←row_congr l.cancel.all e₁,l.signNeg]

end Tern
