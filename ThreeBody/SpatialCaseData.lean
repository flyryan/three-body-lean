module

public import ThreeBody.SpatialCases

/-! # Constraint, scaling and angular momentum checks for the three examples -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Examples

lemma zero_generator : ⟪generator 0 north east,hit⟫ = 0 := by
  norm_num [generator,dot3,dot4,Lt,north,east]

lemma first_part : ⟪generator up north east,upRate⟫ = 1/2 := by
  norm_num [generator,dot3,dot4,Lt,north,east,up,upRate]

lemma second_part : ⟪generator down north east,downRate⟫ = 1/2 := by
  norm_num [generator,dot3,dot4,Lt,north,east,down,downRate]

theorem first_valid (e : ℝ) : Valid masses₁ e first := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [K,vol,d₁,d₂,d₃,α₁,c₁,r₁,r₂,r₃,b₁,b₂,b₃,first,masses₁,
      zero_pair,gap_up,gap_down,hit_size]
  · simp only [closure,first,edge_zero,zero_add,projection]
  · obtain ⟨a,b,c⟩ := fibers
    simp only [fiber,first,a,b,c]
    rfl
  simp only [gauge,b₁,b₂,b₃,first,zero_pair,zero_add,opposite]

theorem first_size : R first = 4 ∧ height first 0 = 4/15 := by
  have hh : Real.sqrt ((225:ℝ)/16) = 15/4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  norm_num [height,sizeSq,R,r₁,r₂,r₃,first,gap_up,gap_down,hit_size,up_size,down_size,hh]

theorem first_spin : angular first north east = 1/2 := by
  norm_num [angular,first,zero_generator,first_part,second_part]

theorem second_valid (e : ℝ) : Valid masses₂ e second := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [K,vol,d₂,d₁,d₃,α₂,c₂,r₁,r₂,r₃,b₁,b₂,b₃,second,masses₂,
      zero_pair,gap_up,gap_down,hit_size]
  · simp only [closure,second,edge_zero,zero_add,add_comm (Space.Q down),projection]
  · obtain ⟨a,b,c⟩ := fibers
    simp only [fiber,second,a,b,c]
    rfl
  simp only [gauge,b₁,b₂,b₃,second,zero_pair,zero_add,add_comm (B down downRate),opposite]

theorem second_size : R second = 4 ∧ height second 0 = 4/15 := by
  have hh : Real.sqrt ((225:ℝ)/16) = 15/4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  norm_num [height,sizeSq,R,r₁,r₂,r₃,second,gap_up,gap_down,hit_size,up_size,down_size,hh]

theorem second_spin : angular second north east = 1/2 := by
  norm_num [angular,second,zero_generator,first_part,second_part]

theorem third_valid (e : ℝ) : Valid masses₃ e third := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [K,vol,d₃,d₁,d₂,α₃,c₃,r₁,r₂,r₃,b₁,b₂,b₃,third,masses₃,
      zero_pair,gap_up,gap_down,hit_size]
  · simp only [closure,third,edge_zero,add_zero,projection]
  · obtain ⟨a,b,c⟩ := fibers
    simp only [fiber,third,a,b,c]
    rfl
  simp only [gauge,b₁,b₂,b₃,third,zero_pair,add_zero,opposite]

theorem third_size : R third = 4 ∧ height third 0 = 4/15 := by
  have hh : Real.sqrt ((225:ℝ)/16) = 15/4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  norm_num [height,sizeSq,R,r₁,r₂,r₃,third,gap_up,gap_down,hit_size,up_size,down_size,hh]

theorem third_spin : angular third north east = 1/2 := by
  norm_num [angular,third,zero_generator,first_part,second_part]

end Examples

end ThreeBody.Space
