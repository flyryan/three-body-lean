module

public import ThreeBody.SpaceNewtonTransportSupport

/-! # Exact matrix transport using signed integer contractions. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

def product (A H : Grid ι) : Grid ι := fun i j => ∑ k, A i k * H k j

def imageNum (A H : Grid ι) : Grid ι := fun i j => ∑ k, product A H i k * A j k

noncomputable def act (A : Grid ι) (d : ℕ) (x : ι → ℝ) (i : ι) :=
  (∑ j, (A i j:ℝ) * x j) / d

noncomputable def dual (A : Grid ι) (d : ℕ) (w : ι → ℝ) (j : ι) :=
  (∑ i, (A i j:ℝ) * w i) / d

lemma observe_dual (A : Grid ι) (d : ℕ) (x w : ι → ℝ) :
    observe w (act A d x) = observe (dual A d w) x := by
  simp only [observe,act,dual,mul_div_assoc',div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma four_sums (f : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have ha (i : ι) : (∑ j, ∑ k, ∑ l, f i j k l) =
      ∑ k, ∑ l, ∑ j, f i j k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [ha]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma image_form (A H : Grid ι) (d : ℕ) (w : ι → ℝ) :
    form H (dual A d w) = form (imageNum A H) w / (d:ℝ)^2 := by
  have hr (i j : ι) : (imageNum A H i j:ℝ) =
      ∑ k, ∑ l, (A i k:ℝ) * H k l * A j l := by
    simp only [imageNum,product,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold form
  simp_rw [hr]
  simp only [dual,mul_div_assoc',div_mul_eq_mul_div,div_div,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  rw [four_sums,Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
  ring

end Transport

end Newton

end ThreeBody.Space
