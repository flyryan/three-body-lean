module

public import Tern.Vanishing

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

/-- A Newtonian four-body platform reflected at its leading velocities
has two real offsets. The same two numbers enter both shifted equations. -/
lemma stage_shift (d:Quad u o i j k) (p:Study m I q v u)
    (r:StudyView m u o i q v Z W N A) (n:perpendicular N u)
    (s:Cove.Stage m u q v o i j k Z W N J U₀ t)
    (g:Flip (share m o i) (share m i o) c (stamp m u o j Z W) (stamp m u o k Z W)):
    let e:=stamp m u o j Z W
    let f:=stamp m u o k Z W
    ∃ a b:ℝ, ∃ χ:ps,
      Pairing (legLine m u o j q) (legLine m u o k q) Z W N c
        (along e) (Moor.side e) (pc a) (pc b) ∧
      Shifted e f (m o+m i) c (Cove.lean m u o i Z) J U₀ a b (beta (stamp m u j k Z W)) χ:=by
  obtain ⟨P,Q,l⟩:=pair_legs p n g
  have z:=still s.view g
  have a:=Cove.area_eq s.fan.one.toGood s.view.one
  rw [mul_comm] at a
  have k₁:=couple d p r n g l (steady r z) rfl a
  have x:=cross_read d p r n
  obtain ⟨p₁,p₂⟩:=k₁.offsets_const d p g l x
  rw [p₁,p₂] at l k₁
  have b:=reflect_Q d p g l k₁ x
  have w:=l.b
  rw [←trunk_project m u o j q v Z W N,←trunk_project m u o k q v Z W N] at w
  have g₁:=wedge_rate s.view.chart ((neg_sq c).trans g.sign) b w
  obtain ⟨v₁,v₂⟩:=stage_tide d r z g.mass k₁
  have y:=s.view.toPlatform.shift v₁
  rw [v₂,torque s.view.toPlatform z] at y
  exact ⟨_,_,_,l,y,g₁.2⟩

end Tern
