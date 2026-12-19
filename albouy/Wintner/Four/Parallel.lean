module

public import Four.Signs

/-! The four-body affine classification for changing shapes. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row Label F} {a b c m : Label → F}
  {i j k l : Label} {x y : V F}

theorem matching (p : Partners m c) (h : All i j k l) (n : ∀ i, c i ≠ 0)
    (f : c i = c k) (g : c j = c l) : m i = m k := by
  have ne : c j+c l ≠ 0 := by rw [←g,←two_mul];exact mul_ne_zero (by norm_num) (n j)
  have e := p h.mid (n j) (n l) ne
  rw [←f] at e
  exact (mul_left_cancel₀ (n i) e).symm

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem balanced (z : Depend D q c) (h : All i j k l) (n : c i ≠ 0)
    (e : c k = c i) (t : c j = -c i) (u : c l = -c i) :
    q i + q k = q j + q l := by
  have eq := z.combine
  rw [h.sum,e,t,u] at eq
  have v : c i • (q i+q k - (q j+q l)) = 0 := calc
    _ = c i • q i + (-c i • q j + (c i • q k + -c i • q l)) := by module
    _ = 0 := eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_left n)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem diff_sum_pair (D : Derivation ℤ F F) (e : q i + q k = q j + q l) :
    diffV D (q i) + diffV D (q k) = diffV D (q j) + diffV D (q l) := by
  rw [←diffV_add,←diffV_add,e]

theorem Flow.changing [Roots F] (s : Flow D q m) (t : Chart D q x y a b)
    (u : Wide q) (ch : Change D q) :
    ∃ i j k l, All i j k l ∧ m i = m k ∧ m j = m l ∧
      q i + q k = q j + q l ∧
      diffV D (q i) + diffV D (q k) = diffV D (q j) + diffV D (q l) := by
  obtain ⟨c,g,z⟩ := t.relation u
  have p : Partners m c := g.partners s ch t u
  have n := p.nowhere_zero g s.apart s.pos z
  obtain ⟨i,j,k,l,h,e,r,f⟩ := p.two_pairs g.balance s.pos n
  have a := matching p h n e.symm (r.trans f.symm)
  have b := matching p h.roll n (r.trans f.symm) e
  have g' := balanced g h (n i) e r f
  exact ⟨i,j,k,l,h,a,b,g',diff_sum_pair D g'⟩

end Four
