module

public import Axis.Split

@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}

variable {x : Label→F}

namespace Board
variable (p : Board q L u x b)
include p


omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem diff (h : diffV D L=0) (i) :
    diffV D (q i) = D (x i) • L + (b i • diffV D u + D (b i) • u) := by
  rw [p.repr,diffV_add,diffV_mul,diffV_mul,h,smul_zero,zero_add]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem normal (h : diffV D L=0) (i) :
    (L ⨯₃ u) ⬝ᵥ diffV D (q i) = b i*((L ⨯₃ u) ⬝ᵥ diffV D u) := by
  rw [p.diff h]
  simp only [dotProduct_add,dotProduct_smul,dot_normal,dot_normal',mul_zero,zero_add,add_zero,
    smul_eq_mul]

omit p [LinearOrder F] [IsStrictOrderedRing F] in
theorem spin_grad (v : Row Label F) (m : Label→F) (L : V F) :
    L ⬝ᵥ spin m q v = ∑ i,m i*((L ⨯₃ q i) ⬝ᵥ v i) := by
  rw [spin,dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul,smul_eq_mul,triple_product_permutation,triple_product_permutation,
    dotProduct_comm]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem outward (h : diffV D L=0) (g : L=spin m q (fun i => diffV D (q i))) :
    L ⬝ᵥ L=(∑ i,m i*b i^2)*((L ⨯₃ u) ⬝ᵥ diffV D u) := by
  conv_lhs => rhs;rw [g]
  rw [spin_grad,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show L ⨯₃ q i=b i • (L ⨯₃ u) by
    rw [p.repr,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add],
    smul_dotProduct,p.normal h,smul_eq_mul,pow_two,mul_assoc,mul_assoc]

theorem side (h : diffV D L=0) (g : L=spin m q (fun i => diffV D (q i))) :
    ∑ i,m i*b i*x i=0 := by
  have a := p.orth
  rw [dotProduct_comm,g,spin_grad] at a
  apply mul_right_cancel₀ (right_ne_zero_of_mul ((p.outward h g) ▸ (dot_pos p.axis).ne' :
    (∑ i,m i*b i^2)*((L ⨯₃ u) ⬝ᵥ diffV D u)≠0))
  rw [zero_mul,sum_mul,←neg_eq_zero,←a,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have c : u ⨯₃ q i=x i • (-(L ⨯₃ u)) := by
    rw [p.repr,map_add,map_smul,map_smul,cross_self,smul_zero,add_zero,cross_anticomm]
  rw [c,smul_dotProduct,neg_dotProduct,p.normal h,smul_eq_mul]
  ring
end Board
end Axis
