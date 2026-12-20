module

public import Dune.Lift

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
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
lemma flat_height (h:perpendicular (shade Z W N a b) (q (t^3))) (m:ι→ℝ)
    (u:Row ι ℝ) (o i:ι) (v:ℝ→Row ι ℝ) :
    a*(inner m u o i q v Z W N).x t+b*(inner m u o i q v Z W N).y t=
      (inner m u o i q v Z W N).z t := by
  have e:=shade_iff.mp (h i o)
  simp only [inner,twig,scaled,coord,Harbor.edge]
  linear_combination e/(t^2)

lemma flat_vertical (h:perpendicular (shade Z W N a b) (q (t^3))) (m:ι→ℝ)
    (u:Row ι ℝ) (o i:ι) (v:ℝ→Row ι ℝ) :
    outer (Harbor.edge q o i) (surround m u o i q) Z N t=
      a*(inner m u o i q v Z W N).P t+b*(inner m u o i q v Z W N).Q t := by
  have e (l:ι) : shade Z W N a b ⬝ᵥ remote m u o (q (t^3)) l=0 := by
    rw [remote,dotProduct_sum]
    exact Finset.sum_eq_zero fun j _=>by rw [toward,dotProduct_smul,h,smul_zero]
  have n : shade Z W N a b ⬝ᵥ pull (surround m u o i q) t=0:=by
    rw [pull,surround,Harbor.residual,dotProduct_smul,dotProduct_sub,e,e,sub_zero,smul_zero]
  simp only [inner,twig,outer]
  rw [←shade_iff.mp n];ring

lemma plane (p:Study m I q v u) (x:X₁=trunk m u o j q v Z W N)
    (y:X₂=trunk m u o k q v Z W N) (d:Quay.Frame X₁ X₂) : Quay.Plane X₁ X₂ := by
  have z:=shelter p x y d
  refine ⟨d,d.apply _ _,?_,?_⟩
  · filter_upwards [z] with s h
    subst X₁;exact below p o j s h
  · filter_upwards [z] with s h
    subst X₂;exact below p o k s h

theorem physical (p:Study m I q v u) (w:StudyView m u o i q v Z W N A)
    (g:Quad u o i j k) (x:X₁=trunk m u o j q v Z W N) (y:X₂=trunk m u o k q v Z W N)
    (d:Quay.Frame X₁ X₂) : Quay.Joined X₁ X₂ (inner m u o i q v Z W N) := by
  have z:=shelter p x y d
  refine ⟨plane p x y d,twig_pair w.toDuo W N w.scaled_ne,?_,?_,lifting g p w.toView x y rfl d⟩
  · filter_upwards [z] with s h;exact flat_height h m u o i v
  · refine (rate_flow w.toDuo N w.scaled_ne).congr ?_
    filter_upwards [z] with s h
    rw [flat_vertical h m u o i v];rfl

end Dune
