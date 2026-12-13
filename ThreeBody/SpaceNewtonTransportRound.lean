module

public import ThreeBody.SpaceNewtonTransportImage

/-! # An integer grid can safely round any quadratic form entry by entry. -/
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

def truncate (H : Grid ι) (d : ℕ) : Grid ι := fun i j => H i j / (d:ℤ)^2

def roundUp [DecidableEq ι] (H : Grid ι) (d : ℕ) : Grid ι :=
  fun i j => truncate H d i j + diag (fun _ => (Fintype.card ι:ℤ)) i j

lemma div_gap {d : ℕ} (hd : 0 < d) (a : ℤ) :
    |(a:ℝ)/(d:ℝ)^2 - ((a/(d:ℤ)^2:ℤ):ℝ)| ≤ 1 := by
  have h : 0 < (d:ℤ)^2 := by positivity
  have hv : 0 < (d:ℝ)^2 := by positivity
  have hl : (((a/(d:ℤ)^2:ℤ):ℝ)) ≤ (a:ℝ)/(d:ℝ)^2 :=
    (le_div_iff₀ hv).mpr (by exact_mod_cast Int.ediv_mul_le a h.ne')
  have hu : (a:ℝ)/(d:ℝ)^2 < ((a/(d:ℤ)^2:ℤ):ℝ) + 1 :=
    (div_lt_iff₀ hv).mpr (by exact_mod_cast Int.lt_ediv_add_one_mul_self a h)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]

lemma form_floor (H : Grid ι) {d : ℕ} (hd : 0 < d) (w : ι → ℝ) :
    form H w / (d:ℝ)^2 - form (truncate H d) w ≤ (∑ i, |w i|)^2 := by
  simp only [form,Finset.sum_div,←Finset.sum_sub_distrib,sq (∑ i, |w i|),
    Finset.sum_mul]
  rw [show (∑ i, |w i| * ∑ j, |w j|) =
      ∑ i, ∑ j, |w i| * |w j| by simp only [Finset.mul_sum]]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  rw [show (H i j:ℝ)*w i*w j/(d:ℝ)^2 - (truncate H d i j:ℝ)*w i*w j =
      ((H i j:ℝ)/(d:ℝ)^2 - (truncate H d i j:ℝ))*w i*w j by ring]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (div_gap hd (H i j))) (abs_nonneg _)

lemma roundUp_bound [DecidableEq ι] (H : Grid ι) {d : ℕ} (hd : 0 < d) (w : ι → ℝ) :
    form H w / (d:ℝ)^2 ≤ form (roundUp H d) w := by
  unfold roundUp
  rw [form_sum,form_diag,add_comm,←sub_le_iff_le_add]
  refine (form_floor H hd w).trans ?_
  simp only [Int.cast_natCast,←Finset.mul_sum]
  simpa only [Int.cast_natCast,sq_abs,Finset.mul_sum] using sqsum (fun i => |w i|)

end Transport

end Newton

end ThreeBody.Space
