module

public import Strait.Volume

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
lemma divider (h : row P 0=0) : ∃ B, P=bump B := by
  have d (i : ι) : px ∣ P i :=
    PowerSeries.X_dvd_iff.mpr (by rw [←PowerSeries.coeff_zero_eq_constantCoeff]; exact congrFun h i)
  choose B u using d
  exact ⟨B,funext u⟩

omit [Fintype ι] in
lemma normal_axis (l : Line x u) (h : x ⬝ᵥ y=0) (o : ι) : axis u o y=0 := by
  funext i
  simp only [axis,sub_dotProduct,l.project h o i,sub_self,Pi.zero_apply]

omit [Fintype ι] in
lemma axial_axis (l : Line x u) (e : Four.Apart u) (o : ι) :
    Function.Injective (axis u o x) := by
  intro i j h
  apply l.inject e
  simpa only [axis,sub_dotProduct,Beam.angle,sub_left_inj] using h

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma second_column (o : ι) (x : V ℝ) (i : ι) :
    row (column q v t o x) 2 i*2=force m (q t) i ⬝ᵥ x := by
  have e := congrArg (atₚ 0) (column_d2 s₀ h₀ o x i)
  rw [head_jet,PowerSeries.coeff_derivative,PowerSeries.coeff_derivative,
    Nat.cast_zero,Nat.cast_one] at e
  norm_num at e
  exact e

lemma open_column (l : Line x (q t)) (e : x ⬝ᵥ y=0) (o : ι) :
    ∃ B, column q v t o y=bump B ∧ row B 0=axis (v t) o y ∧ row B 1=0 := by
  obtain ⟨B,b⟩ := divider (show row (column q v t o y) 0=0 by
    rw [column_origin,normal_axis l e o])
  refine ⟨B,b,?_,?_⟩
  · rw [←bump_row,b.symm,column_next s₀ h₀]
  rw [←bump_row,b.symm]
  funext i
  have d := second_column s₀ h₀ o y i
  have w : force m (q t) i ⬝ᵥ y=0 := by
    simp only [force,sum_dotProduct,smul_dotProduct]
    apply sum_eq_zero
    intro j _
    rw [l j i,smul_dotProduct,e,smul_zero,smul_zero]
  rw [w] at d
  exact (mul_eq_zero.mp d).resolve_right two_ne_zero

end Strait
