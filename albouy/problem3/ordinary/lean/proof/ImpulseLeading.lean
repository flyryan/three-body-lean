import ImpulseResidue

/-! Count the samples by tracking the leading coefficient as well as the degree. -/
namespace Three.Impulse
noncomputable section
open Polynomial
variable {p q r : Datum} {a b c : Variation}

def Leading (f : ℝ[X]) (n : ℕ) (t : ℝ) : Prop := f.natDegree ≤ n ∧ f.coeff n = t

namespace Leading

variable {f g : ℝ[X]} {n m : ℕ} {u v : ℝ}

theorem mul (hf : Leading f n u) (hg : Leading g m v) :
    Leading (f*g) (n+m) (u*v) :=
  ⟨natDegree_mul_le_of_le hf.1 hg.1, by
    rw [coeff_mul_add_eq_of_natDegree_le hf.1 hg.1, hf.2, hg.2]⟩

theorem add (hf : Leading f n u) (hg : Leading g n v) :
    Leading (f+g) n (u+v) :=
  ⟨natDegree_add_le_of_degree_le hf.1 hg.1, by rw [coeff_add, hf.2, hg.2]⟩

theorem sub (hf : Leading f n u) (hg : Leading g n v) :
    Leading (f-g) n (u-v) :=
  ⟨(natDegree_sub_le f g).trans (max_le hf.1 hg.1), by rw [coeff_sub, hf.2, hg.2]⟩

theorem const (x : ℝ) : Leading (C x) 0 x := by simp [Leading]

theorem raise (hf : f.natDegree ≤ n) : Leading f (n+1) 0 :=
  ⟨Nat.le_succ_of_le hf, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hf)⟩

theorem top {f : ℝ[X]} (hf : f.Monic) : Leading f f.natDegree 1 :=
  ⟨le_rfl, hf.coeff_natDegree⟩

theorem drop (hf : Leading f n 0) (h : 0 < n) : f.natDegree < n := by
  rcases hf.1.eq_or_lt with he|hl
  · have hh := hf.2
    rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hh
    simpa [hh] using h
  · exact hl

end Leading

theorem lead_N (p : Datum) : Leading (N p) 2 1 := by
  simpa [degree_N] using Leading.top (monic_N p)

theorem lead_D (p : Datum) : Leading (D p) 1 2 := by
  have hx : Leading (X + C p.d) 1 1 := by
    simpa [natDegree_X_add_C] using Leading.top (monic_X_add_C p.d)
  simpa [D] using (Leading.const 2).mul hx

theorem lead_M (p : Datum) (a : Variation) : Leading (M p a) 3 (a.w * 2) := by
  have t := (Leading.const a.w).mul (lead_D p)
  have u := (Leading.const p.w).mul ((Leading.const 2).mul (Leading.const a.d))
  have v := ((t.add (Leading.raise u.1)).mul (lead_N p))
  have z := ((Leading.const p.w).mul (lead_D p)).1
  have e := v.sub (Leading.raise (natDegree_mul_le_of_le z (degree_L p a)))
  simpa [M] using e

def term (p q r : Datum) (a : Variation) : ℝ[X] := M p a * N q ^ 2 * N r ^ 2
def numerator (p q r : Datum) (a b c : Variation) : ℝ[X] :=
  term p q r a + term q r p b + term r p q c

theorem lead_term (p q r : Datum) (a : Variation) : Leading (term p q r a) 11 (a.w * 2) := by
  have hh (v : Datum) : Leading (N v ^ 2) 4 1 := by
    simpa [sq] using (lead_N v).mul (lead_N v)
  simpa [term] using ((lead_M p a).mul (hh q)).mul (hh r)

theorem lead_all (p q r : Datum) (a b c : Variation) :
    Leading (numerator p q r a b c) 11 ((a.w + b.w + c.w) * 2) := by
  simp only [add_mul]
  exact ((lead_term p q r a).add (lead_term q r p b)).add (lead_term r p q c)

end
end Three.Impulse
