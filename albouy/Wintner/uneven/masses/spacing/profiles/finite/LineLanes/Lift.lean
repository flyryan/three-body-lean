module

public import LineLanes.Gather
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
namespace LineLanes
open Polynomial
variable {a b k n j : ℕ}


open Submodule

/-- An exact dependence in characteristic zero cannot hide in a divisibility test modulo 31.
Apply the test to the image of the entries modulo 31 times their own
integer span. Finite generation is essential. -/
theorem detect {K : Type} [Field K] [CharZero K] (x : ℕ → K) (s : List ℕ) (support : ∀ j, j ∉ s → x j=0)
    (test : ∀ {A : Type} [AddCommGroup A] (f : K →+ A),
      Killed (f ∘ x) → ∀ j∈s, f (x j)=0) (j : ℕ) : x j=0 := by
  let I : Ideal ℤ := Ideal.span {(31:ℤ)}
  let S := span ℤ (x '' (s.toFinset : Set ℕ))
  have hgen : S.FG := by
    rw [fg_def]
    exact ⟨_,s.toFinset.finite_toSet.image x,rfl⟩
  have hx (i : ℕ) : x i ∈ S := by
    by_cases g : i ∈ s
    · exact subset_span ⟨i,by simpa using g,rfl⟩
    · exact support i g ▸ S.zero_mem
  let U := I • S
  let f := U.mkQ.toAddMonoidHom
  have hz (i : ℕ) : f (x i) = 0 ↔ x i ∈ U :=
    Submodule.Quotient.mk_eq_zero _
  have h : Killed (f ∘ x) := by
    intro i
    simp only [Function.comp_apply,←map_nsmul]
    change U.mkQ _=0
    rw [mkQ_apply,Quotient.mk_eq_zero]
    rw [←natCast_zsmul]
    exact smul_mem_smul (show ((31:ℕ):ℤ) ∈ I from Ideal.subset_span (by simp)) (hx i)
  have inc : S ≤ I • S := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (hz i).mp (test f h i (by simpa using hi))
  obtain ⟨r,hr,w⟩:=exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I S hgen inc
  have ne : r ≠ 0 := by
    rintro rfl
    have hh : (31:ℤ) ∣ 0-1 := Ideal.mem_span_singleton.mp hr
    exact (by decide : ¬ (31:ℤ) ∣ 0-1) hh
  have a:=w _ (hx j)
  rw [zsmul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by exact_mod_cast ne)

end LineLanes
