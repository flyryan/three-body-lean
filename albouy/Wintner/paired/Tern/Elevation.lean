module

public import Tern.Origin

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

lemma shift_limit (p:Look c z w f₀ f Z W N A) (s:Reed.Straight z w Z):
    Tendsto (fun t=>t^3*scaled z N t) atTop (𝓝 0):=by
  have a:=Harbor.limit_dot (tendsto_const_nhds (x:=N)) (s.2.comp Skiff.clock)
  rw [dotProduct_zero] at a
  have b:=((Skiff.scale p.toDuo p.toBinary.toCompass).pow 2).mul a
  rw [mul_zero] at b
  refine b.congr' ?_
  filter_upwards [scaled_axis p.toDuo N] with t h
  simp only [Function.comp_apply,dotProduct_smul,dotProduct_sub,p.toView.norm,sub_zero,
    smul_eq_mul,h,axis]
  ring

lemma shift_flat (p:Look c z w f₀ f Z W N A):
    Tendsto (scaled z W) atTop (𝓝 0):=by
  have a:=(project p.toBinary.line W).lim
  rw [PowerSeries.constantCoeff_C,dotProduct_comm,p.toView.flat] at a
  have b:=((Skiff.scale p.toDuo p.toBinary.toCompass).pow 2).mul a
  rw [mul_zero] at b
  exact b.congr' ((scaled_axis p.toDuo W).mono fun _ g=>g.symm)

lemma third_plane (d:Chart X₁ X₂ e e₁ J U₀ t)
    (p:Joined X₁ X₂ X₃) (x:Tendsto X₃.x atTop (𝓝 h)) (x₀:h≠0)
    (y:Tendsto X₃.y atTop (𝓝 0))
    (z:Tendsto (fun s=>s^3*X₃.z s) atTop (𝓝 0))
    (l:Tendsto (fun s=>s^3*X₁.z s) atTop (𝓝 a))
    (r:Tendsto (fun s=>s^3*X₂.z s) atTop (𝓝 b)):
    a*e₁.b-e.b*b=0:=by
  have x₁:=d.left.x.lim
  have x₂:=d.right.x.lim
  have y₁:=d.left.y.lim
  have y₂:=d.right.y.lim
  rw [Reed.cc_line] at x₁ x₂ y₁ y₂
  have w:=(((l.mul y₂).sub (y₁.mul r)).mul x).add (((x₁.mul r).sub (l.mul x₂)).mul y)
  have w₁:=d.det_read.lim.mul z
  rw [mul_zero] at w₁
  rw [mul_zero,add_zero] at w
  apply (mul_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq w w₁ ?_)).resolve_right x₀
  filter_upwards [d.valid,p.height] with s m n
  rw [←n]
  unfold zx zy left right
  field_simp

end Tern
