module

public import Dune.Share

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
def invL (x:ℝ→V ℝ) (t:ℝ) := (len (x t))⁻¹
def slope (x y:ℝ→V ℝ) (r:ℝ→ℝ) (s:ℝ) :=
  s*(invL x s^3-invL y s^3)/r s

lemma chord (a:0<b) (c:0<d) :
    (b⁻¹+d⁻¹)*(b⁻¹^3-d⁻¹^3)=
      (d^2-b^2)*(b⁻¹^2*d⁻¹^2)*(b⁻¹^2+b⁻¹*d⁻¹+d⁻¹^2) := by
  field_simp;ring

lemma spread {V₀:V ℝ} (u:t • (Y-X)=a • V₀) :
    t*(len Y^2-len X^2)=a*((V₀ ⬝ᵥ X)+(V₀ ⬝ᵥ Y)) := by
  have j:=congrArg (fun Z=>Z ⬝ᵥ (X+Y)) u
  simp only [dotProduct_add,smul_dotProduct,sub_dotProduct,smul_eq_mul,dotProduct_comm Y X] at j
  rw [len_sq,len_sq];linear_combination j

lemma chord_eq (h:∀ᶠ t in atTop, x t≠0 ∧ y t≠0 ∧ t • (y t-x t)=r₀ t • n t ∧
    r t=r₀ t*(Z ⬝ᵥ n t) ∧ r t≠0) :
    ∀ᶠ t in atTop,
      ((invL x t+invL y t)*(Z ⬝ᵥ n t))*slope x y r t =
        ((n t ⬝ᵥ x t)+(n t ⬝ᵥ y t))*(invL x t^2*invL y t^2)*
          (invL x t^2+invL x t*invL y t+invL y t^2) := by
  filter_upwards [h] with t q
  obtain ⟨b,c,d,e,g⟩:=q
  have l:=chord (len_pos b) (len_pos c)
  have a:=spread d
  unfold slope
  rw [←mul_div_assoc,div_eq_iff g,e]
  unfold invL
  linear_combination (Z ⬝ᵥ n t)*t*l+
    (Z ⬝ᵥ n t)*((len (x t))⁻¹^2*(len (y t))⁻¹^2)*
      ((len (x t))⁻¹^2+(len (x t))⁻¹*(len (y t))⁻¹+(len (y t))⁻¹^2)*a

end Dune
