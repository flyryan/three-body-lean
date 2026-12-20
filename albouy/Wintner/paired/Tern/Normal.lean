module

public import Tern.Elevation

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

lemma third_normal (p:Bare (pr N (legLine m u o j q)) 0) (v:ℝ→Row ι ℝ) (Z W:V ℝ):
    ∃ a:ℝ,Tendsto (fun s:ℝ=>s^3*(trunk m u o j q v Z W N).z s) atTop (𝓝 a):=by
  refine ⟨cc (row (pr N (legLine m u o j q)) 3),?_⟩
  change Tendsto (fun s:ℝ=>s^3*(trunk m u o j q v W N Z).y s) atTop _
  rw [trunk_project]
  exact third_limit p

lemma last_sign (x:a*e₁.b-e.b*b=0) (z:e₁.b≠0) (y:e.b=(-c)*e₁.b):a= -c*b:=by
  rw [y] at x
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a- -c*b)*e₁.b=0 from by linear_combination x)).resolve_right z

lemma normal (d:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o)) (h:Compatible m u Z)
    (l:Reed.Straight (Harbor.edge q o i) (Harbor.edge v o i) Z)
    (g:Flip (share m o i) (share m i o) c (stamp m u o j Z W) (stamp m u o k Z W))
    (r:Pairing (legLine m u o j q) (legLine m u o k q) Z W N c α β γ σ):
    Tendsto (fun s=>s^3*(pr N (legLine m u o j q) s- -c*pr N (legLine m u o k q) s))
      atTop (𝓝 0):=by
  obtain ⟨_,_,_,p₁,p₂⟩:=d.lens p.run.mass y h
  have t:=Cove.stage d p w y p₁ p₂
  obtain ⟨b₁,h₁⟩:=third_normal r.n v Z W
  obtain ⟨b₂,h₂⟩:=third_normal r.m v Z W
  have x:=third_plane t.view.chart t.view.joined w.scaled_limit (pow_pos w.positive 2).ne'
    (shift_flat w) (shift_limit w l) h₁ h₂
  have e:(stamp m u o k Z W).b≠0:=by
    intro i
    exact (g.active t.fan).2 (by rw [g.cross,i,mul_zero])
  have m₁:=last_sign x e g.cross
  have f:=h₁.sub (h₂.const_mul (-c))
  rw [←m₁,sub_self] at f
  refine f.congr' ?_
  filter_upwards with s
  change s^3*(trunk m u o j q v W N Z).y s- -c*(s^3*(trunk m u o k q v W N Z).y s)=_
  rw [trunk_project,trunk_project]
  ring

end Tern
