import ImpulseLeading

/-! A polynomial identity of variations isolates each of the three edges. -/
namespace Three.Impulse
noncomputable section
open Polynomial
variable {p q r : Datum} {a b c : Variation}

def zero (a : Variation) : Prop := a.d = 0 ∧ a.h = 0 ∧ a.w = 0

theorem clear (h : distinct p q) (k : distinct p r)
    (e : numerator p q r a b c = 0) : zero a := by
  apply residue h k
  have ht : N p ^ 2 ∣ term q r p b := dvd_mul_left _ _
  have hu : N p ^ 2 ∣ term r p q c := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hm : N p ^ 2 ∣ numerator p q r a b c := e.symm ▸ dvd_zero _
  exact (dvd_add_left ht).mp ((dvd_add_left hu).mp hm)

theorem rotate (e : numerator p q r a b c = 0) :
    numerator q r p b c a = 0 := by
  unfold numerator at *
  rw [add_assoc, add_comm] at e
  exact e

theorem resolve (hpq : distinct p q) (hpr : distinct p r) (hqr : distinct q r)
    (e : numerator p q r a b c = 0) : zero a ∧ zero b ∧ zero c :=
  ⟨clear hpq hpr e, clear hqr hpq.symm (rotate e), clear hpr.symm hqr.symm (rotate (rotate e))⟩

theorem eval_term (p q r : Datum) (a : Variation) (s : ℝ) :
    eval s (term p q r a) =
      change p a s * base p s ^ 2 * base q s ^ 2 * base r s ^ 2 := by
  simp only [term, eval_mul, eval_pow, eval_M, eval_N]

theorem vanishes (s : ℝ)
    (h : change p a s + change q b s + change r c s = 0) :
    eval s (numerator p q r a b c) = 0 := by
  simp only [numerator, eval_add, eval_term]
  calc
    _ = (change p a s + change q b s + change r c s) *
        base p s ^ 2 * base q s ^ 2 * base r s ^ 2 := by ring
    _ = 0 := by rw [h, zero_mul, zero_mul, zero_mul]

theorem twelve (hpq : distinct p q) (hpr : distinct p r) (hqr : distinct q r)
    {s : Fin 12 → ℝ} (hinj : Function.Injective s)
    (h : ∀ i, change p a (s i) + change q b (s i) + change r c (s i) = 0) :
    zero a ∧ zero b ∧ zero c := by
  apply resolve hpq hpr hqr
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun i => vanishes _ (h i))
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (lead_all p q r a b c).1

theorem eleven (hpq : distinct p q) (hpr : distinct p r) (hqr : distinct q r)
    {s : Fin 11 → ℝ} (hinj : Function.Injective s) (hw : a.w + b.w + c.w = 0)
    (h : ∀ i, change p a (s i) + change q b (s i) + change r c (s i) = 0) :
    zero a ∧ zero b ∧ zero c := by
  apply resolve hpq hpr hqr
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun i => vanishes _ (h i))
  have hh := lead_all p q r a b c
  rw [hw, zero_mul] at hh
  rw [Fintype.card_fin]
  exact hh.drop (by decide)

end
end Three.Impulse
