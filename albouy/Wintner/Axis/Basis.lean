module

public import Axis.Sheet

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}

omit [CharZero F] in
theorem sum_line {A C h : ι→F} {u v : F}
    (p : ∀ k∈S, h k=A k*u+C k*v) (g : ∑ k∈S, lineWeight w d h k=0) :
    (∑ k∈S, lineWeight w d A k)*u+(∑ k∈S, lineWeight w d C k)*v=0 := by
  rw [sum_mul,sum_mul,←sum_add_distrib]
  refine (sum_congr rfl ?_).trans g
  intro k hk
  unfold lineWeight;rw [p k hk];ring

namespace Sheet
variable (s : Sheet D S x d w)
include s

omit [CharZero F] in
theorem basis (p : i∈S) (q : j∈S) (n : x i*D (x j) ≠ x j*D (x i)) :
    ∃ a c, Span (still D) S x d w i j a c := by
  classical
  have f (k : ι) : ∃ a∈still D, ∃ b∈still D, k∈S → x k=a*x i+b*x j := by
    by_cases g : k∈S
    · obtain ⟨a,m,b,l,t⟩ := s.rank i p j q n k g
      exact ⟨a,m,b,l,fun _ => t⟩
    exact ⟨0,(still D).zero_mem,0,(still D).zero_mem,fun h => (g h).elim⟩
  choose A a C c e using f
  have t (k : ι) (g : k∈S) : D (x k)=A k*D (x i)+C k*D (x j) := by
    have r := congrArg D (e k g)
    rw [map_add,D.leibniz,D.leibniz,show D (A k)=0 from a k,show D (C k)=0 from c k] at r
    simpa only [mul_zero,add_zero,smul_eq_mul] using r
  have f₁ := sum_line e s.f
  have f₂ := sum_line t s.g
  refine ⟨A,C,(fun k _ => a k),(fun k _ => c k),e,?_,?_⟩
  · apply mul_right_cancel₀ (sub_ne_zero.mpr n)
    linear_combination D (x j)*f₁ - x j*f₂
  apply mul_right_cancel₀ (sub_ne_zero.mpr n)
  linear_combination x i*f₂ - D (x i)*f₁
end Sheet
end Axis
