import IsoResidueFinal

/-! Bounding the cofactor at the pole of the covering map. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


omit [CharZero K] [CharZero E] in
lemma log_regular {u : E} (a : Local S u) (d : Law Z) (s : Stable S Z)
    (i : Z u=0) (x : E) : ratio Z x ∈ S := by
  by_cases e : x=0
  · simp [ratio,e]
  obtain ⟨n,g⟩:=a.clear x
  obtain ⟨k,b⟩:=a.regular_log d s g (mul_ne_zero (pow_ne_zero _ a.ne) e)
  rw [product d (pow_ne_zero _ a.ne) e,power d a.ne,
      show ratio Z u=0 by rw [ratio,i,zero_div],mul_zero,mul_zero,zero_add,sub_zero] at b
  exact b

theorem origin (t : LineField.Chart φ D Z δ) (i : φ X*A ∈ atPrime φ prime_X)
    (v : H∈atPrime φ prime_X) (x : E) :
    φ X ^ 2 * (H * ratio (IsoResidue.along D Z A) x) ∈ atPrime φ prime_X := by
  let R:=atPrime φ prime_X
  have m:=local_at t.toParameter prime_X
  have n:=m.log t.dx (t.stableD prime_X) x
  have l:=log_regular m t.dy (t.stableZ prime_X) t.variable.2 x
  have r : φ X ^ 2 * D A ∈ R := by
    have j : φ X ^ 2 * D A = φ X*D (φ X*A) - φ X*A := by
      rw [prodD t.dx,t.variable.1]
      ring
    rw [j]
    exact R.sub_mem (R.mul_mem m.reg (t.stableD prime_X _ i)) i
  convert R.mul_mem v (R.sub_mem (R.mul_mem r l) (R.mul_mem i n)) using 1
  unfold ratio IsoResidue.along
  simp only [div_eq_mul_inv]
  ring
end
end Three.IsoGlobal
