module

public import LineGrid.Plan

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


/-! Divide by a coordinate of maximal size, independently on the two projective lines.
This reduction does not assume that either original parameter is integral. -/

variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}

structure Pair (A : ValuationSubring ℝ) (x : ℝ) where
  w : ℝ
  a : FieldAt A
  b : FieldAt A
  numerator : Over A (w*x) a
  denominator : Over A w b
  full : a ≠ 0 ∨ b ≠ 0

theorem exists_pair (A : ValuationSubring ℝ) (x : ℝ) : Nonempty (Pair A x) := by
  by_cases h : x∈A
  · obtain ⟨a,p⟩:=Over.iff.mpr h
    exact ⟨⟨1,a,1,by simpa only [one_mul] using p,.one,.inr one_ne_zero⟩⟩
  have z : x≠0:=fun t=>h (t.symm ▸ A.zero_mem)
  obtain ⟨b,p⟩:=Over.iff.mpr ((A.mem_or_inv_mem x).resolve_left h)
  exact ⟨⟨x⁻¹,1,b,by simpa only [inv_mul_cancel₀ z] using Over.one (A:=A),p,.inl one_ne_zero⟩⟩

def mono {R : Type} [CommRing R] (a b : R) (n i : ℕ) := a^i*b^(n-i)

lemma Pair.mono (p : Pair A x) {i : ℕ} (u : i≤d) :
    Over A (p.w^d*x^i) (LineAtlas.mono p.a p.b d i) := by
  refine ((p.numerator.pow i).mul (p.denominator.pow (d-i))).congr ?_ rfl
  rw [mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le u]

lemma Pair.small (p : Pair A x) {z : ℝ} (u : Over A z 0) (n : ℕ) :
    Over A (p.w^n*z) 0 := ((p.denominator.pow n).mul u).congr rfl (mul_zero _)

lemma Pair.offset (p : Pair A x) {z : ℝ} {c : FieldAt A} (t : Over A z c) :
    Over A (p.w*(x-z)) (p.a-p.b*c) := by
  rw [mul_sub]
  exact p.numerator.sub (p.denominator.mul t)

end

end LineAtlas
