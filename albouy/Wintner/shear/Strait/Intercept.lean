module

public import Strait.Window

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

omit [Fintype ι] in
lemma section_of_volume (h : tri (Beam.cut σ P) (Beam.cut σ B) (Beam.cut σ D)=0)
    (e : row B 1=0) (d : row D 1=0) :
    tri (Beam.cut σ (row P 0)) (Beam.cut σ (row B 0)) (Beam.cut σ (row D 0))=0 ∧
    tri (Beam.cut σ (row P 1)) (Beam.cut σ (row B 0)) (Beam.cut σ (row D 0))=0 := by
  have b' (i : ι) : PowerSeries.constantCoeff (δ (B i))=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_derivative,Nat.cast_zero,
      zero_add,zero_add,mul_one]
    exact congrFun e i
  have d' (i : ι) : PowerSeries.constantCoeff (δ (D i))=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_derivative,Nat.cast_zero,
      zero_add,zero_add,mul_one]
    exact congrFun d i
  have p' (i : ι) : PowerSeries.constantCoeff (δ (P i))=atₚ 1 (P i) := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_derivative,Nat.cast_zero,
      zero_add,zero_add,mul_one]
  have h₀ := congrArg PowerSeries.constantCoeff h
  have h₁ := congrArg PowerSeries.constantCoeff (congrArg δ h)
  simp only [row,PowerSeries.coeff_zero_eq_constantCoeff,Beam.cut,tri,Matrix.vec3_dotProduct,
    cross_apply,Matrix.cons_val,map_add,map_sub,map_mul,map_zero,Derivation.leibniz,smul_eq_mul,
    b',d',p',sub_zero,mul_zero,add_zero,zero_add] at h₀ h₁ ⊢
  exact ⟨h₀,by linear_combination h₁⟩

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma conditions (l : Line x (q t)) (o : ι) (e : x ⬝ᵥ y=0) (d : x ⬝ᵥ z=0)
    (h : ∀ᶠ r in 𝓝 t,leanOn (q r)) (σ : Label→ι) :
    tri (Beam.cut σ (axis (q t) o x)) (Beam.cut σ (axis (v t) o y))
      (Beam.cut σ (axis (v t) o z))=0 ∧
    tri (Beam.cut σ (axis (v t) o x)) (Beam.cut σ (axis (v t) o y))
      (Beam.cut σ (axis (v t) o z))=0 := by
  obtain ⟨B,b,b₀,b₁⟩ := open_column s₀ h₀ l e o
  obtain ⟨D,a,a₀,a₁⟩ := open_column s₀ h₀ l d o
  have v' := section_of_volume (volume s₀ h₀ h o x y z b a σ) b₁ a₁
  rwa [column_origin,column_next s₀ h₀,b₀,a₀] at v'

end Strait
