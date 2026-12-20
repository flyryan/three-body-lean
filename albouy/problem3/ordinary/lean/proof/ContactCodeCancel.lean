import ContactCodeMatrix

/-! Cancellation of the nonzero polynomial multiplier by a field derivation. -/
namespace Three.ContactCode
noncomputable section
open Polynomial
variable {K : Type} [Field K] [CharZero K] {y : K} {B : ℤ}
  {D : K → K} {a : Coeff} {r : Line} {v : ℕ → K} {rs : List Row} {n : ℕ}


def poly : Coeff → Polynomial ℤ
  | [] => 0
  | z::l => C z + X*poly l

omit [CharZero K] in
lemma eval (y : K) (l : Coeff) :
    Polynomial.eval₂ (Int.castRingHom K) y (poly l)=evalAt y l := by
  induction l with
  | nil => rw [poly,eval₂_zero,evalAt]
  | cons z l h =>
    rw [poly,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,h,evalAt];rfl

lemma integer (B : ℤ) (l : Coeff) : Polynomial.eval B (poly l)=digits B l := by
  induction l with
  | nil => rw [poly,eval_zero,digits]
  | cons z l h =>
    rw [poly,eval_add,eval_mul,eval_C,eval_X,h,digits]

theorem survives (d : Law D) (h : D y≠0) (m : digits B a≠0) :
    evalAt y a≠0 := by
  intro z
  apply h
  rw [←eval] at z
  apply RateBridge.fixed _ d _ z
  · intro e
    have v : poly a=0 := Polynomial.map_injective (Int.castRingHom K)
      (Int.cast_injective (α:=K)) (e.trans (Polynomial.map_zero _).symm)
    apply m
    rw [←integer,v,eval_zero]
  intro l
  exact intCast_mem d.ker l

theorem eliminate (d : Law D) (h : D y≠0) (m : digits B a≠0)
    (c : ∀ j, j<n → accepted B ((a,r)::rs) j=true)
    (w : valid y v n rs) : read y r v n=0 :=
  (mul_eq_zero.mp (combine c w)).resolve_left (survives d h m)

end
end Three.ContactCode
