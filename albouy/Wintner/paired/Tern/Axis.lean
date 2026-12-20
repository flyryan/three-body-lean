module

public import Tern.Geometry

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
/-- The pair points along the first axis even through the third row
    when the leading horizontal tidal torque cancels. -/
structure Steady (n:ℝ→V ℝ) (Z W N:V ℝ):Prop where
  along : Read (pr Z n) 1
  side : Bare (pr W n) 0
  extra : row (pr W n) 3=0
  high : Bare (pr N n) 0

lemma Zip.zeroScale (p:Bare r₀ 0) (h:row r₀ 3=0) (c:ℝ) :
    Zip r₀ (signed c r₀) 0 0:=by
  have a:Bare (signed c r₀) 0:=(p.scale c).relabel (mul_zero _)
  refine (Zip.start p a).adjust rfl ?_
  unfold signed
  rw [row_scale _ p.all,h,mul_zero,sub_zero]

lemma Pairing.axis (s:Pairing x y Z W N c α β γ σ) (v:View Z W N)
    (a:Steady n Z W N) :
    Zip (fun t=>n t ⬝ᵥ x t) (signed c (fun t=>n t ⬝ᵥ y t)) α γ:=by
  have g:=(Zip.diag a.along).mul s.a
  have l:=(Zip.zeroScale a.side a.extra (-1)).mul s.b
  have h:=Zip.zeros a.high a.high s.n ((s.m.scale c).relabel (mul_zero _))
  have b:=((g.add l).add h).adjust (show _=α by ring) (show _=γ by ring)
  apply b.same
  · filter_upwards with t
    rw [expand v]
    rfl
  filter_upwards with t
  simp only [signed,pr,expand v (n t) (y t)]
  ring

lemma Pairing.inverse (s:Pairing x y Z W N c α β γ σ) (v:View Z W N)
    (e:(α^2+β^2)*τ^2=1) (b:Read (invL x) τ) (d:Read (invL y) τ)
    (hx:∀ᶠ t in atTop,x t≠0) (hy:∀ᶠ t in atTop,y t≠0) :
    Zip (invL x) (invL y) τ (-(τ^3)*(α*γ+β*σ)):=by
  apply (s.length v).inverse e b d
  · filter_upwards [hx] with t h
    rw [invL,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 (len_pos h).ne')]
  filter_upwards [hy] with t h
  rw [invL,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 (len_pos h).ne')]

end Tern
