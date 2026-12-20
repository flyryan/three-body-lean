module

public import Dune.Derivatives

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
def scaled (z:ℝ→V ℝ) (Z:V ℝ) (s:ℝ) := coord z Z s/s^2
def rate (w:ℝ→V ℝ) (Z:V ℝ) (s:ℝ) := s*coord w Z s
def outer (z f:ℝ→V ℝ) (Z W:V ℝ) (s:ℝ) := (W ⬝ᵥ pull f s)/scaled z Z s
def bind (c:ℝ) (z:ℝ→V ℝ) (s:ℝ) := c*s^6/radius z (s^3)^3

def twig (c:ℝ) (z w f:ℝ→V ℝ) (Z W N:V ℝ) : Quay.Path :=
  ⟨scaled z Z,scaled z W,scaled z N,rate w Z,rate w W,rate w N,
    outer z f Z Z,outer z f Z W,bind c z⟩

lemma square : Jetty.Flow (fun s=>s^2) (fun s=>2/3*s^2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s m
  convert hasDerivAt_pow 2 s using 1
  norm_num;field_simp

lemma identity : Jetty.Flow (fun s=>s) (fun s=>s/3) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s m
  convert hasDerivAt_id' s using 1
  field_simp

lemma scaled_flow (p:Duo c z w f₀ f) (Z:V ℝ) :
    Jetty.Flow (scaled z Z) (fun s=>rate w Z s-2/3*scaled z Z s) := by
  have a:=coord_flow (p.law.mono fun _ e=>e.1) Z
  refine (a.div square ((eventually_gt_atTop (0:ℝ)).mono fun s e=>(pow_pos e 2).ne')).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s e
  simp only [rate,scaled];field_simp

lemma rate_flow (p:Duo c z w f₀ f) (W:V ℝ) (r:∀ᶠ s in atTop,scaled z Z s≠0) :
    Jetty.Flow (rate w W) (fun s=>rate w W s/3-bind c z s*scaled z W s+
      scaled z Z s*outer z f Z W s/s^3) := by
  have a:=coord_flow (p.law.mono fun _ e=>e.2) W
  refine (identity.mul a).congr ?_
  filter_upwards [clock.eventually p.gravity,eventually_gt_atTop (0:ℝ),r] with s e k u
  rw [outer,mul_div_cancel₀ _ u]
  simp only [rate,scaled,coord,bind,e,dotProduct_add,dotProduct_smul,pull,smul_eq_mul]
  field_simp;ring

theorem twig_pair (p:Duo c z w f₀ f) (W N:V ℝ) (r:∀ᶠ s in atTop,scaled z Z s≠0) :
    Quay.Pair (twig c z w f Z W N) :=
  ⟨r,scaled_flow p Z,scaled_flow p W,scaled_flow p N,rate_flow p Z r,rate_flow p W r⟩

end Dune
