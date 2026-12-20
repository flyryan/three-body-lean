module

public import Moor.Divide

@[expose] public section
noncomputable section
namespace Moor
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
lemma tide_triple (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u) :
    let e:=stamp m u o j Z W
    let e':=stamp m u o k Z W
    let γ:=breadth (Harbor.edge q o i)
    let a:=share m o i
    let b:=share m i o
    Triple (Quay.tide (inner m u o i q v Z W N)) (T₀ e+T₀ e')
      (T₁ a b γ e+T₁ a b γ e') (T₂ a b γ e+T₂ a b γ e'):=by
  have s:=((source_triple d p r n).add (source_triple d.swap p r n)).congr
    (sum_sources d m q Z W)
  have l:=s.sub ((clear_tilt r).kill (r.pressure Z))
  simp only [sub_zero] at l
  exact l

def effect (m:ι→ℝ) (o i j:ι) (q:ℝ→Row ι ℝ) (W:V ℝ) :=
  meanLeg (Skiff.gap q i j) (Skiff.gap q o j) W (share m o i) (share m i o)

def E₀ (e:Stern.Edge) := (beta e)^3 * side e
def E₂ (a b:ℝ) (γ:ps) (e:Stern.Edge) :=
  pc (a*b)*γ^2*swell (beta e) (along e) (side e)

lemma effect_triple (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u) :
    let e:=stamp m u o j Z W
    Triple (effect m o i j q W) (E₀ e) 0
      (E₂ (share m o i) (share m i o) (breadth (Harbor.edge q o i)) e):=
  (pairs d p r n).average

lemma foot (p:Study m I q v u) (o j:ι) (Z:V ℝ) :
    Bare (fun s=>coord (group m u o j q) Z s/s^3)
      (line (Z ⬝ᵥ (u j-u o)) (Z ⬝ᵥ rise m u o j)) := by
  have w:=(leg_clear p o j).onto Z
  rw [ribbon_project] at w
  refine w.congr ?_
  filter_upwards with s
  simp only [legLine,Skiff.home,coord,group,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  ring

lemma column_clear (p:Study m I q v u) (o j:ι) (Z W N:V ℝ) :
    let e:=stamp m u o j Z W
    let t:=trunk m u o j q v Z W N
    Bare t.x (along e) ∧ Bare t.y (side e):=⟨foot p o j Z,foot p o j W⟩

end Moor
