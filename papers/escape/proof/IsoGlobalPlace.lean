import IsoGlobalExact

/-! Reducing a rational function at a finite parameter value. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


open LineValue
variable (t : LineField.Chart φ D Z δ)
def place (t : LineField.Chart φ D Z δ) (a : K) : LineValue.Point K E where
  S := atPrime φ (prime_X_sub_C a)
  u := φ (X-C a)
  i := φ.comp C
  loc := local_at t.toParameter (prime_X_sub_C a)
  constant _ := image _ _ _

include t

lemma at_x (a : K) : Value (place t a) (φ X) a :=
  ⟨1,(place t a).S.one_mem,by change φ X - φ (C a) = φ (X-C a)*1;rw [map_sub,mul_one]⟩

lemma at_c (a k : K) : Value (place t a) (φ (C k)) k := (place t a).const k

lemma at_unit (k l : K) (n : a^2=1) :
    Value (place t a) (φ (C k) + φ (C l) / φ X^2) (k+l) := by
  have e : a^2 ≠ 0 := n.symm ▸ one_ne_zero
  have u:=(at_c t a k).add ((at_c t a l).div ((at_x t a).pow 2) e)
  rwa [n,div_one] at u
end
end Three.IsoGlobal
