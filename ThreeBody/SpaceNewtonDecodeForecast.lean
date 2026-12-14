module

public import ThreeBody.SpaceNewtonDecodeLimit

/-! # A 168-stage rational forward evaluator with certified sensor error -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

structure Estimate where
  center : ℚ
  radius : ℚ
  stages : ℕ
  deriving Repr

/-- One stage is an exact rational multiply-and-add in Horner evaluation.
The leading coefficient is loaded directly. -/
def horner (x : ℚ) : Coeff → ℚ × ℕ
  | [] => (0,0)
  | a::l =>
    if l.isEmpty then (a,0) else
      let t := horner x l
      (a + x*t.1, t.2 + 1)

theorem horner_ok (x : ℚ) (p : Coeff) :
    (horner x p).1 = arithmetic x p ∧ (horner x p).2 = p.length - 1 := by
  induction p with
  | nil => simp [horner,arithmetic]
  | cons a l ih =>
    cases l with
    | nil => simp [horner,arithmetic]
    | cons b l =>
      rw [horner,arithmetic]
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,ih.1,ih.2,List.length_cons]
      simp

/-- Both m and δ are in physical multiplier units. There is no velocity
rescaling to be applied by the caller. -/
def predict (m δ : ℚ) (i : Index) : Estimate :=
  let r := horner (m/2) (coefficients i)
  let e : ℚ := (pickOutput i).radius + tailCost (coefficients i)*(δ/2)
  ⟨r.1 / Seven.base, e / Seven.base, r.2⟩

theorem count_each (m δ : ℚ) (i : Index) : (predict m δ i).stages = 12 := by
  change (horner _ _).2 = 12
  rw [(horner_ok _ _).2,coefficients,List.length_cons,Nat.add_sub_cancel]
  unfold pickOutput
  split
  · exact (Seven.digits _).1.1
  exact (Seven.digits _).2.1.1

theorem count_all (m δ : ℚ) :
    (∑ i : Index, (predict m δ i).stages) = 168 := by
  simp [count_each,Index]

theorem forward {m δ : ℚ} (hx : |x| ≤ 1) (he : Seven.Within x τ d₀)
    (hm : |(m:ℝ)| ≤ 2) (hδ : |2*x-(m:ℝ)| ≤ (δ:ℝ)) (i : Index) :
    |reading τ d₀ i - ((predict m δ i).center:ℝ)| ≤ ((predict m δ i).radius:ℝ) := by
  let y := ((m/2:ℚ):ℝ)
  have hy : |y| ≤ 1 := by
    rw [show y = (m:ℝ)/2 by simp [y],abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hd : |x-y| ≤ ((δ/2:ℚ):ℝ) := by
    simp only [y,Rat.cast_div,Rat.cast_ofNat,abs_le] at hδ ⊢
    constructor <;> linarith
  have hn : 0 ≤ (tailCost (coefficients i):ℝ) := by
    suffices h : ∀ l : Coeff, 0 ≤ (tailCost l:ℝ) from h _
    intro l
    induction l with
    | nil => simp [tailCost]
    | cons a l ih => rw [tailCost,Int.cast_add,Int.cast_natCast]; positivity
  have hp := (tail_lip (coefficients i) hy hx).trans (mul_le_mul_of_nonneg_left hd hn)
  have hu : |reading τ d₀ i * Seven.base - ev (coefficients i) x| ≤
      ((pickOutput i).radius:ℝ) := by
    rw [coefficients,ev,link]
    exact Seven.Output.error_bound (covered he i)
  have hw := (abs_sub_le _ _ _).trans (add_le_add hu hp)
  simp only [predict,(horner_ok _ _).1,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,
    Rat.cast_natCast,arithmetic_cast]
  rw [le_div_iff₀ Seven.base_pos,←abs_of_pos Seven.base_pos,←abs_mul,
    abs_of_pos Seven.base_pos,sub_mul,div_mul_cancel₀ _ Seven.base_pos.ne']
  simpa [y] using hw

end Ribbon.Recover

end Newton

end ThreeBody.Space
