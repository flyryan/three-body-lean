module

public import Reed.Balance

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
lemma two_terms (g:Quad u o i j k) (m:ι→ℝ) (Z:V ℝ) :
    field m u o Z=tidal (m j) (u j-u o) Z+tidal (m k) (u k-u o) Z:=by
  rw [field_eq,Ferry.tide,g.outside,Finset.sum_insert (Finset.notMem_singleton.mpr g.sep),
    Finset.sum_singleton]

lemma floor (g:Quad u o i j k) (m₀:∀ l,0<m l) (a:Radius u r) (z:Z ⬝ᵥ Z=1):
    -(m j+m k)/r^3 ≤ Z ⬝ᵥ field m u o Z:=by
  have x:=a _ _ g.jo.symm
  have y:=a _ _ g.swap.jo.symm
  have w:0<r:=x ▸ len_pos (sub_ne_zero.mpr g.jo)
  have c:∀ l,0 ≤ (3*m l*(Z ⬝ᵥ (u l-u o))/r^5)*(Z ⬝ᵥ (u l-u o)):=by
    intro l
    rw [div_mul_eq_mul_div,mul_assoc,←sq]
    have:=m₀ l
    positivity
  rw [two_terms g,tidal,tidal,x,y,dotProduct_add,dotProduct_sub,dotProduct_sub,
    dotProduct_comm (u j-u o),dotProduct_comm (u k-u o)]
  simp only [dotProduct_smul,z,smul_eq_mul,mul_one]
  rw [neg_div,add_div]
  linarith only [c j,c k]

lemma distinct (g:Quad u o i j k) (m₀:∀ l,0<m l) (a:Radius u r) (z:Z ⬝ᵥ Z=1):
    Skiff.slope (m o+m i) Z (field m u o Z)/lead (m o+m i)≠turn m r:=by
  have d:=lead_pos (add_pos (m₀ o) (m₀ i))
  have x:=a _ _ g.jo.symm
  have w:0<r:=x ▸ len_pos (sub_ne_zero.mpr g.jo)
  have b:0<(m j+m k)/r^3:= by have:=m₀ j;have:=m₀ k;positivity
  have c:0<(m o+m i)/r^3:= by have:=m₀ o;have:=m₀ i;positivity
  rw [Skiff.slope,mul_right_comm,mul_div_cancel_right₀ _ d.ne',turn,g.sum,inv_pow,←div_eq_mul_inv]
  have e:=floor g m₀ a z
  rw [neg_div] at e
  simp only [add_div] at *
  linarith

end Reed
