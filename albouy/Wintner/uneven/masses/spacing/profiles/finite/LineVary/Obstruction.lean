module

public import LineVary.Transport

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [Field A] [Field K]
variable {I : Type} [Fintype I] [CharZero A] {p : LineScale.Params A} {d : Table I A}
  {y : Flight I (Biv A)}

/-- A formal solution over the polynomial ring in both squared scales. -/
def Model (d : Table I A) (y : Flight I (Biv A)) : Prop :=
  Base (push pin d) y (width A) (height A)

def determinant (y : Flight I (Biv A)) (n : ℕ) := coeff n (vol y)

def test (y : Flight I (Biv A)) (n : ℕ) : Biv A :=
  (determinant y n).divX

omit [CharZero A] in
lemma Model.fiber [CharZero K] (a : Model d y) (i : I) (h : Data p d)
    (g : Polynomial A →+* K) (n : ℕ) : g ((determinant y n).coeff 0)=0 := by
  have m:=transfer (g.comp Polynomial.C) (g Polynomial.X) h
  rw [←table] at m
  exact flat i a m (read_width g) (read_height g) n

theorem Model.axial (a : Model d y) (i : I) (h : Data p d) (n : ℕ) :
    (determinant y n).coeff 0=0 := by
  let _ : Infinite A := Infinite.of_injective (Nat.cast : ℕ→A) Nat.cast_injective
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_zero]
  exact a.fiber i h (Polynomial.evalRingHom z) n

theorem Model.factor (a : Model d y) (i : I) (h : Data p d) (n : ℕ) :
    width A * test y n = determinant y n := by
  have e:=Polynomial.X_mul_divX_add (determinant y n)
  rw [a.axial i h n,map_zero,add_zero] at e
  exact e

omit [CharZero A] in
/-- The tests after removing the common factor in the transverse
weight have no common root on its zero line, even over extensions. -/
theorem Model.no_root [CharZero K] (a : Model d y) (i : I) (h : Data p d)
    (hp : p.n ≠ 0) (v : Live p) (g : Polynomial A →+* K) :
    ∃ n, 6 ≤ n ∧ n ≤ 23 ∧ g ((test y n).coeff 0) ≠ 0 := by
  have m:=transfer (g.comp Polynomial.C) (g Polynomial.X) h
  rw [←table] at m
  have n : (rebase (g.comp Polynomial.C) (g Polynomial.X) p).n≠0 :=
    fun r=>hp ((_root_.map_eq_zero (g.comp Polynomial.C)).mp r)
  have l:=stays (g.comp Polynomial.C) (g Polynomial.X) v
  obtain ⟨k,b,c,x⟩:=surviving i a (constant g d) (read_width g)
      (vary_width g) (fixed_height g) (read_height g) m n l
  refine ⟨k,b,c,?_⟩
  rw [test,Polynomial.coeff_divX]
  exact x

#print axioms Model.no_root

end

end LineVary
