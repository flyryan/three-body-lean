module

public import Reed.FieldFloor

@[expose] public section
noncomputable section
namespace Reed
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
lemma central (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o)) (a:Radius u r) :
    W ⬝ᵥ field m u o Z=0 := by
  have l:=stretch p a y.toView y.first_ne y.one
  have f:=stretch p a y.toView y.last_ne y.two
  let X₁:=trunk m u o j q v Z W N
  let X₂:=trunk m u o k q v Z W N
  have chart:Quay.Chart X₁ X₂ (stamp m u o j Z W) (stamp m u o k Z W)
      (turn m r) (turn m r) 0 :=
    ⟨column_read p o j Z W N,column_read p o k Z W N,l,f,y.base⟩
  have v₁ : Quay.Frame X₁ X₂ :=
    ⟨column_drive (p.toExterior.group_arc o j) _ _ _,
      column_drive (p.toExterior.group_arc o k) _ _ _,chart.valid⟩
  have n:=g.plane y.one y.two
  obtain ⟨α,b,c,d⟩:=exact_slope w
  have e:=cancel chart (physical p w g rfl rfl v₁) (assembled g p w n l f)
    (segment p a g.jo).1 b c d (rate_zero p a chart) (distinct g p.run.mass a y.toView.line)
  simp only [stamp,Stern.Edge.weight,piece,dotProduct_sub] at e
  rw [two_terms g]
  simp only [tidal,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    dotProduct_comm W Z,y.toView.flat,mul_zero,sub_zero,
    dotProduct_comm (u j-u o) Z,dotProduct_comm (u k-u o) Z]
  linear_combination e

omit [Fintype ι] in
lemma reflections (g:Pattern X Y a b Z) (e:len X≠len (Y-X))
    (t:View Z W N) : W ⬝ᵥ (tidal a X Z+tidal b Y Z)=0:=by
  obtain ⟨d,w⟩:=g
  obtain ⟨rfl,h⟩:=w.resolve_left e
  simp only [tidal,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,←d,
    dotProduct_comm W Z,t.flat,mul_zero,sub_zero,dotProduct_comm X Z,dotProduct_comm Y Z]
  rcases h with rfl|rfl <;>
    simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,t.line,dotProduct_comm W Z,t.flat] <;>
    ring

theorem zero (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o))
    (h:Pattern (u j-u o) (u k-u o) (m j) (m k) Z) :
    W ⬝ᵥ field m u o Z=0:=by
  by_cases e:len (u j-u o)=len ((u k-u o)-(u j-u o))
  · rw [sub_sub_sub_cancel_right] at e
    exact central g p w y (certify g rfl h.1.symm e.symm)
  rw [two_terms g]
  exact reflections h e y.toView

end Reed
