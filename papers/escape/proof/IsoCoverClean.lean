import IsoCoverEnds

/-! A pole in either pair supplies the exact simple-pole hypothesis. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


def good (S : Subring E) (D Z : E → E) (A H : E) :=
  H∈S ∨ ∃ w, Crossing S w D (IsoResidue.along D Z A) ∧ Simple S w H

variable (t : LineField.Chart φ D Z δ)
include t

theorem at_root (j : Prime p) (f : p∣X-C u) (d : δ u=0) (i : u≠0)
    (b₀ : read a b u ≠ 0) (n : u≠v) (k : r≠0)
    (m : Value (place t u) x w) :
    good (atPrime φ j) D Z (base φ a b) (pair φ u v r + x) := by
  have e : atPrime φ j = (place t u).S := by
    have l := (j.irreducible.associated_of_dvd (prime_X_sub_C u).irreducible f).dvd_dvd
    exact le_antisymm (transfer t.inj j (prime_X_sub_C _) l.2)
      (transfer t.inj (prime_X_sub_C _) j f)
  rw [e]
  exact Or.inr ⟨_,cross t b₀ d i,at_simple t n i k m⟩

omit [CharZero K] [CharZero E] in
theorem regular_pair (j : Prime p) (d : ¬p∣X-C u) (e : ¬p∣X-C v) (r : K) :
    pair φ u v r ∈ atPrime φ j := by
  let R:=atPrime φ j
  rw [pair,div_eq_mul_inv,mul_inv]
  exact R.mul_mem (R.mul_mem (image φ j _) (image φ j _))
    (R.mul_mem (Locus.inverse t.inj j d) (Locus.inverse t.inj j e))
end
end Three.IsoCover
