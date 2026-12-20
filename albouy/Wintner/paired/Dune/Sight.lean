module

public import Dune.PairFlow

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
variable {f₀ : ℝ→V ℝ}
lemma scaled_axis (p:Duo c z w f₀ f) (Z:V ℝ) :
    ∀ᶠ s in atTop,scaled z Z s=Skiff.unit z s^2*(Z ⬝ᵥ axis z s) := by
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s r t
  rw [scaled,coord,unit_sq,axis,direction,ray,dotProduct_smul,smul_eq_mul]
  field_simp

structure Look (c:ℝ) (z w f₀ f:ℝ→V ℝ) (Z W N A:V ℝ) : Prop
    extends Duo c z w f₀ f where
  toView : View Z W N
  toBinary : Binary c z w Z A
  feedback : ∀ n, Grid n (pull f)

variable (p:Look c z w f₀ f Z W N A)
include p

lemma Look.line_read : Read (fun s=>Z ⬝ᵥ axis z s) 1 := by
  have h:=project p.toBinary.line Z
  rw [p.toView.line,map_one] at h;exact h

lemma Look.scaled_limit : Tendsto (scaled z Z) atTop (𝓝 ((ρ c)^2)) := by
  have y:=p.line_read.lim
  rw [map_one] at y
  have a:=((scale p.toDuo p.toBinary.toCompass).pow 2).mul y
  rw [mul_one] at a
  exact a.congr' ((scaled_axis p.toDuo Z).mono fun _ g=>g.symm)

lemma Look.positive : 0<ρ c := by
  have :=lead_pos p.mass
  unfold ρ;positivity

lemma Look.scaled_ne : ∀ᶠ s in atTop,scaled z Z s≠0 :=
  p.scaled_limit.eventually_ne (pow_pos p.positive 2).ne'

lemma Look.scaled_grid : All (scaled z Z) := fun n=>
  (((p.toBinary.regular n).size.pow 2).mul (p.line_read.all n)).congr ((scaled_axis p.toDuo Z).mono fun _ g=>g.symm)

lemma Look.tilt : Read (Quay.tilt (twig c z w f Z W N)) 0 := by
  have a:=project p.toBinary.line W
  rw [dotProduct_comm W Z,p.toView.flat,map_zero] at a
  refine Quay.vanish p.line_read (by simp) a ?_
  filter_upwards [p.scaled_ne,scaled_axis p.toDuo Z,scaled_axis p.toDuo W] with s g l k
  change _*(scaled z W s/scaled z Z s)=_
  rw [←mul_div_assoc,div_eq_iff g,l,k];ring

end Dune
