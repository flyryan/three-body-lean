module

public import Moor.Moved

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
def ripple (σ α β:ps) := -3*σ^5*β*α
def swell (σ α β:ps) := hh*σ^5*β*(15*(σ*α)^2-3)
def plume (σ α β:ps) := hh*σ^5*β*(-35*σ^4*α^3+15*σ^2*α)
def disturb (σ β l r:ps) := σ^3*l-3*hh*σ^5*β*r

def Wave (y:ℝ→V ℝ) (W:V ℝ) (α β γ σ χ:ps) (a:ℝ) :=
  ∀ t:ℝ,Cubic (fun s=>W ⬝ᵥ leg t (y s))
    (pc t*(σ^3*β)) (pc t*(pc a*γ*ripple σ α β))
    (pc t*((pc a*γ)^2*swell σ α β)) (pc t*((pc a*γ)^3*plume σ α β+χ))

lemma Moved.wave (along:Moved x z y a) (c₁:Clear x ξ) (c₂:Clear z (γ • constV Z))
    (wl:W ⬝ᵥ Z=0) (zl:Z ⬝ᵥ Z=1)
    (p:Read (invL y) σ) (r:∀ᶠ s in atTop,len (y s)≠0):
    Wave y W (constV Z ⬝ᵥ ξ) (constV W ⬝ᵥ ξ) γ σ
      (disturb σ (constV W ⬝ᵥ ξ) (third x W) (correction x)) a:=by
  intro t
  have b:=along.proj c₁ c₂ W
  have d:=along.cube c₁ c₂ p r
  simp only [dotProduct_smul,smul_eq_mul,const_dot,wl,map_zero,mul_zero] at b
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,const_dot,zl,map_one,mul_one,
    dotProduct_comm ξ (constV Z)] at d
  have h:=(d.prod b).scalar t
  convert h using 1
  · funext s
    simp only [leg,dotProduct_smul,smul_eq_mul,invL];ring
  all_goals simp only [ripple,swell,plume,disturb];ring

end Moor
