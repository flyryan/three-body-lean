import PoleFlatCycles

/-! An orthonormal pair for any chosen normal. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}


structure Pair (l : V ℝ) where
  i : V ℝ
  j : V ℝ
  ii : i ⋆₃ i = 1
  ij : i ⋆₃ j = 0
  jj : j ⋆₃ j = 1
  li : l ⋆₃ i = 0
  lj : l ⋆₃ j = 0

lemma unit_length (d : x ≠ 0) : ((len x)⁻¹ • x) ⋆₃ ((len x)⁻¹ • x) = 1 := by
  have h := length_pos d
  rw [mul_dot,dot_mul,len_sq]
  field_simp

theorem exists_pair (l : V ℝ) : Nonempty (Pair l) := by
  obtain ⟨a⟩ := Frame.axes l
  refine ⟨⟨_,_,unit_length a.hi,?_,unit_length a.hj,?_,?_⟩⟩
  · rw [mul_dot,dot_mul,a.ij,mul_zero,mul_zero]
  · rw [dot_mul,dot_comm,a.il,mul_zero]
  · rw [dot_mul,dot_comm,a.jl,mul_zero]

namespace Pair
variable (a : Pair l)

def add (s t : ℝ) := s • a.i + t • a.j

theorem left (s t : ℝ) : a.i ⋆₃ a.add s t = s := by
  rw [add,dot_add,dot_mul,dot_mul,a.ii,a.ij,mul_one,mul_zero,add_zero]

theorem right (s t : ℝ) : a.j ⋆₃ a.add s t = t := by
  rw [add,dot_add,dot_mul,dot_mul,dot_comm a.j a.i,a.jj,a.ij,mul_one,mul_zero,zero_add]

theorem flat (s t : ℝ) : l ⋆₃ a.add s t = 0 := by
  rw [add,dot_add,dot_mul,dot_mul,a.li,a.lj,mul_zero,mul_zero,add_zero]

theorem i_ne : a.i ≠ 0 := by
  intro k
  have w := a.ii
  rw [k,dot_zero] at w
  exact zero_ne_one w

theorem independent : a.i ×₃ a.j ≠ 0 := by
  intro e
  have u := double_cross a.j a.i a.j
  rw [e,cross_zero,a.jj,dot_comm a.j a.i,a.ij,one_smul,zero_smul,sub_zero] at u
  exact a.i_ne u.symm

end Pair

end
end Three.PoleFlat
