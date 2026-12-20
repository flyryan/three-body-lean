module

public import Dune.Chord

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
/-- The two gaps approach the same linearly stretched edge. -/
structure Slice (x y n:ℝ→V ℝ) (r r₀ : ℝ→ℝ) (X A Z:V ℝ) : Prop where
  one : Stroke x X A
  two : Stroke y X A
  axis : Tops n (constV Z)
  unit : Z ⬝ᵥ Z=1
  apart : X≠0
  shift : ∀ᶠ t in atTop,t • (y t-x t)=r₀ t • n t
  weight : ∀ᶠ t in atTop,r t=r₀ t*(Z ⬝ᵥ n t)
  positive : ∀ᶠ t in atTop,r t≠0

namespace Slice
variable (p:Slice x y n r r₀ X A Z)
include p

lemma front_read : Read (fun s=>Z ⬝ᵥ n s) 1 := by
  have g:=project p.axis Z
  rw [p.unit,map_one] at g;exact g

lemma slope_read (b:Read (invL x) α) (d:Read (invL y) α) :
    Read (Dune.slope x y r) (3*line (Z ⬝ᵥ X) (Z ⬝ᵥ A)*α^5) := by
  have c := (b.add d).mul p.front_read
  have e : PowerSeries.constantCoeff ((α+α)*1)≠0 := by
    have l:=tendsto_nhds_unique b.lim ((len_limit p.one.lim).inv₀ (len_pos p.apart).ne')
    rw [mul_one,map_add,l]
    have :=len_pos p.apart;positivity
  have h (q:ℝ→V ℝ) (y:Stroke q X A) :
      Read (fun s=>n s ⬝ᵥ q s) (line (Z ⬝ᵥ X) (Z ⬝ᵥ A)) := by
    have a : constV Z ⬝ᵥ ribbon X (-A) = line (Z ⬝ᵥ X) (Z ⬝ᵥ A) := by
      apply ((dot (fixed Z) y).unique (y.onto Z))
    rw [←a];exact dot p.axis y
  have t:=(((h x p.one).add (h y p.two)).mul ((b.pow 2).mul (d.pow 2))).mul
    (((b.pow 2).add (b.mul d)).add (d.pow 2))
  have q:=p.one.lim.eventually_ne p.apart
  have u:=p.two.lim.eventually_ne p.apart
  have eq:=chord_eq (q.and (u.and (p.shift.and (p.weight.and p.positive))))
  obtain ⟨R,i,j⟩:=Quay.solve c e t eq
  have a : (α+α)*1≠0 := fun l=>e (by rw [l,map_zero])
  suffices o:R=3*line (Z ⬝ᵥ X) (Z ⬝ᵥ A)*α^5 by rwa [o] at i
  apply mul_left_cancel₀ a
  rw [j];ring

end Slice

end Dune
