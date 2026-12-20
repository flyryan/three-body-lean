module

public import Tern.Center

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

/-- For either relative stretching regime the horizontal offsets vanish.
This compares the positions of the groups only through a finite asymptotic row. -/
theorem reflected_positions (d:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o)) (h:Compatible m u Z)
    (g:Flip (share m o i) (share m i o) c (stamp m u o j Z W) (stamp m u o k Z W)):
    Pairing (legLine m u o j q) (legLine m u o k q) Z W N c
      (along (stamp m u o j Z W)) (Moor.side (stamp m u o j Z W)) 0 0:=by
  obtain ⟨s,u₁,t,p₁,p₂⟩:=d.lens p.run.mass y h
  have a:=Cove.stage d p w y p₁ p₂
  by_cases z:Horizon.mixed (stamp m u o j Z W).path
  · have n:=d.plane y.one y.two
    obtain ⟨P,Q,_,l,k₁⟩:=stage_shift d p w n a g
    have i:Safe (stamp m u j k Z W):=
      ((gap_stroke p j k).inverse w.toView (n _ _) (normal_rise n _ _ _) (m k)
        (sub_ne_zero.mpr d.jk.symm)).1
    obtain ⟨x₁,x₂⟩:=g.active a.fan
    obtain ⟨r,v⟩:=k₁.mixed p₁.toGood x₁ x₂ (p₁.toGood.mixing.mp z)
      a.view.chart.apart a.view.one i
    rwa [r,v,map_zero] at l
  have k₀:len (u k-u o)=len (u k-u j):=a.fan.circle.mp z
  have j₀:len (u j-u o)=len (u k-u o):=a.fan.diagram.1
  exact center_zero d p w y g (Reed.certify d (j₀.trans k₀) k₀ rfl)

/-- Newtonian hypotheses as in the reflected cluster theorem, before taking a sign. -/
theorem horizontal (d:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o)) (h:Compatible m u Z):
    ∃ c:ℝ,Flip (share m o i) (share m i o) c (stamp m u o j Z W) (stamp m u o k Z W) ∧
      Pairing (legLine m u o j q) (legLine m u o k q) Z W N c
        (along (stamp m u o j Z W)) (Moor.side (stamp m u o j Z W)) 0 0:=by
  obtain ⟨_,_,_,p₁,p₂⟩:=d.lens p.run.mass y h
  have a:=Cove.stage d p w y p₁ p₂
  obtain ⟨c,g⟩:=arrange a.fan (Cove.proportions d p w y h)
  exact ⟨c,g,reflected_positions d p w y h g⟩

end Tern
