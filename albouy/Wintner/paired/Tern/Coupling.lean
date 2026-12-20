module

public import Tern.Pressure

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

lemma cross_read (d:Quad u o i j k) (p:Study m I q v u)
    (r:StudyView m u o i q v Z W N A) (n:perpendicular N u):
    Read (invL (Skiff.gap q j k)) (beta (stamp m u j k Z W)):=
  ((gap_stroke p j k).inverse r.toView (n _ _) (normal_rise n _ _ _) (m k)
    (sub_ne_zero.mpr d.jk.symm)).2

lemma Match.offsets_const (d:Quad u o i j k) (p:Study m I q v u)
    (g:Flip a b c (stamp m u o j Z W) (stamp m u o k Z W))
    (l:Pairing (legLine m u o j q) (legLine m u o k q) Z W N c α β γ σ)
    (r:Match (Skiff.gap q i j) (Skiff.gap q o j) (Skiff.gap q i k) (Skiff.gap q o k)
      y₀ Z W (share m o i) (share m i o) c (m j) α β γ σ τ)
    (x:Read (invL (Skiff.gap q j k)) κ):
    γ=pc (cc γ) ∧ σ=pc (cc σ):=by
  have m₁:m j=m k:=g.mass
  have a₁:=load_zip d p.run.mass m₁ l.a g.sign x (τ:=τ) r.axial v W N
  have b₁:=load_zip d p.run.mass m₁ l.b ((neg_sq c).trans g.sign) x (τ:=τ) r.lateral v Z N
  exact ⟨fixed_offset p l.a g.axial a₁,fixed_offset p l.b g.cross b₁⟩

lemma reflect_Q (d:Quad u o i j k) (p:Study m I q v u)
    (g:Flip a b c (stamp m u o j Z W) (stamp m u o k Z W))
    (l:Pairing (legLine m u o j q) (legLine m u o k q) Z W N c α β γ σ)
    (r:Match (Skiff.gap q i j) (Skiff.gap q o j) (Skiff.gap q i k) (Skiff.gap q o k)
      y₀ Z W (share m o i) (share m i o) c (m j) α β γ σ τ)
    (x:Read (invL (Skiff.gap q j k)) κ):
    Zip (trunk m u o j q v Z W N).Q (signed (-c) (trunk m u o k q v Z W N).Q)
      (loadBase (m o+m i) (m j) (-c) β κ τ)
      (loadStep (m o+m i) (m j) (-c) σ κ (changeW α β γ σ τ)):=
  load_zip d p.run.mass g.mass l.b ((neg_sq c).trans g.sign) x (τ:=τ) r.lateral v Z N

end Tern
