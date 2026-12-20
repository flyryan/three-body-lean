module

public import Moor.Clear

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
def Moved (x z y:ℝ→V ℝ) (a:ℝ) := ∀ᶠ s in atTop,y s=x s+(a/s) • z s
def third (x:ℝ→V ℝ) (W:V ℝ) := row (fun s=>W ⬝ᵥ x s) 3
def correction (x:ℝ→V ℝ) := row (fun s=>x s ⬝ᵥ x s) 3
namespace Moved
variable (along:Moved x z y a) (c₁:Clear x ξ) (c₂:Clear z η)
include along c₁ c₂

lemma proj (Z:V ℝ):
    Cubic (fun s=>Z ⬝ᵥ y s) (constV Z ⬝ᵥ ξ) (pc a*(constV Z ⬝ᵥ η)) 0 (third x Z):=by
  have b:=(c₁.onto Z).plus_one.plus (Cubic.down ((c₂.onto Z).scale a))
  simp only [add_zero,zero_add] at b
  refine b.same ?_
  filter_upwards [along] with s b₁
  rw [b₁,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

lemma shape :
    Cubic (fun s=>len (y s)^2) (ξ ⬝ᵥ ξ) (2*pc a*(ξ ⬝ᵥ η)) ((pc a)^2*(η ⬝ᵥ η))
      (correction x):=by
  have b:=((c₁.dot c₁).plus_one.plus (Cubic.down ((c₁.dot c₂).scale (2*a)))).plus
    (Cubic.down (((c₂.dot c₂).scale (a^2)).slide))
  simp only [add_zero,zero_add,map_pow,map_mul,map_ofNat] at b
  refine b.same ?_
  filter_upwards [along] with s b₁
  simp only [b₁,len_sq,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm (z s) (x s)]
  ring

lemma cube (b:Read (invL y) α) (r:∀ᶠ s in atTop,len (y s)≠0):
    Cubic (fun s=>invL y s^3) (α^3) (-3*pc a*α^5*(ξ ⬝ᵥ η))
      (hh*(pc a)^2*α^5*(15*(α*(ξ ⬝ᵥ η))^2-3*(η ⬝ᵥ η)))
      (hh*α^5*((pc a)^3*(-35*α^4*(ξ ⬝ᵥ η)^3+15*α^2*(ξ ⬝ᵥ η)*(η ⬝ᵥ η))-3*correction x)):=by
  apply cube_scale b (along.shape c₁ c₂)
  filter_upwards [r] with s v
  unfold invL
  field_simp

end Moved

end Moor
