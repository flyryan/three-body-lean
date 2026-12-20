module

public import Dune.Sources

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
variable {N₁:V ℝ}
def shade (Z W N:V ℝ) (a b:ℝ) := N-a • Z-b • W

lemma shade_ne (h:View Z W N) (a b:ℝ) : shade Z W N a b≠0 := by
  intro d
  have e:=congrArg (fun P=>N ⬝ᵥ P) d
  simp [shade,dotProduct_sub,dotProduct_smul,h.up,h.norm,h.normal] at e

lemma shade_iff : shade Z W N a b ⬝ᵥ X=0 ↔ a*(Z ⬝ᵥ X)+b*(W ⬝ᵥ X)=N ⬝ᵥ X := by
  rw [shade,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  constructor <;>intro t <;> linarith

lemma shade_of {Q₀:Row ι ℝ} (a:X ⨯₃ Y≠0) (n:Harbor.flat Q₀)
    (d:∀ T,perpendicular T Q₀ → T ⬝ᵥ X=0) (e:∀ T,perpendicular T Q₀ → T ⬝ᵥ Y=0)
    (k:K ⬝ᵥ X=0) (l:K ⬝ᵥ Y=0) : perpendicular K Q₀ := by
  obtain ⟨P,h,p⟩:=n
  have t:P ⨯₃ K=0:=by
    by_contra f
    exact a (Harbor.line f (d P p) k (e P p) l)
  obtain ⟨r,w⟩:=parallel h t
  intro i j
  rw [w,smul_dotProduct,p,smul_zero]

lemma independent (x y z x₁ x₂ y₁:ℝ→V ℝ) (Z W N:V ℝ)
    (d:Quay.det (column x y z Z W N) (column x₁ x₂ y₁ Z W N) t≠0) :
    x (t^3) ⨯₃ x₁ (t^3)≠0 := by
  intro e
  have q:=cross_dot_cross Z W (x (t^3)) (x₁ (t^3))
  rw [e,dotProduct_zero] at q
  apply d
  simp only [Quay.det,column,coord]
  linear_combination -((t^3)⁻¹)^2*q

end Dune
