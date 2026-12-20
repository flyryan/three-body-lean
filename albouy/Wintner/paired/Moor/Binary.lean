module

public import Moor.Jump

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
def breadth (z:ℝ→V ℝ) := (row (Skiff.unit z) 0)^2
def beam (z:ℝ→V ℝ) (s:ℝ) := Skiff.unit z s^2 • axis z s

section
variable (watch:Look c z w f₀ f Z W N A)
include watch

lemma pair_clear : Clear (beam z) (breadth z • constV Z):=
  (Clear.pair_axis watch).scale ((Clear.pair_unit watch).pow 2)

lemma scaled_basic (P:V ℝ) :
    Bare (scaled z P) (breadth z * pc (P ⬝ᵥ Z)):=by
  have b:=(pair_clear watch).onto P
  rw [dotProduct_smul,smul_eq_mul,const_dot] at b
  apply b.congr
  filter_upwards [scaled_axis watch.toDuo P] with s d
  rw [d,beam,dotProduct_smul,smul_eq_mul]

lemma bright : Bare (scaled z Z) (breadth z):=by
  simpa only [watch.toView.line,map_one,mul_one] using scaled_basic watch Z

lemma solid : cc (breadth z)=(ρ c)^2:=
  tendsto_nhds_unique (bright watch).start.lim watch.scaled_limit

lemma solid_ne : breadth z≠0:=by
  intro e
  have h:=solid watch
  rw [e,map_zero] at h
  exact (pow_pos watch.positive 2).ne h
end

def legLine (m:ι→ℝ) (u:Row ι ℝ) (o j:ι) (q:ℝ→Row ι ℝ) (s:ℝ) :=
  Skiff.home m u q j s-Skiff.home m u q o s

lemma leg_clear (p:Study m I q v u) (o j:ι) :
    Clear (legLine m u o j q) (ribbon (u j-u o) (-rise m u o j)):=
  ((Clear.home p j).sub (Clear.home p o)).change (group_pos p o j)

end Moor
