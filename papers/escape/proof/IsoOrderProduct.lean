import IsoOrderLead

/-! The leading term of a product is the product of the leading terms. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


lemma Lead.left (d : Law D) (v : Lead D φ n y b) (x : R) :
    Lead D φ n (x*y) (φ x*b) := by
  induction n generalizing x y b with
  | zero => rw [Lead] at v ⊢;rw [map_mul,v]
  | succ k ih =>
    rw [Lead,map_mul,v.zero,mul_zero,prodD d]
    refine ⟨rfl,?_⟩
    have h:=(ih v.lower (D x)).add d (ih v.diff x)
    convert h using 1
    ring

lemma Lead.mul (d : Law D) (u : Lead D φ n x a) (v : Lead D φ m y b) :
    Lead D φ (n+m) (x*y) (a*b) := by
  induction n generalizing m x a y b with
  | zero =>
    rw [Lead] at u
    rw [Nat.zero_add,←u]
    exact v.left d x
  | succ k ih =>
    induction m generalizing x a y b with
    | zero =>
      rw [Lead] at v
      rw [Nat.add_zero,mul_comm x,mul_comm a,←v]
      exact u.left d y
    | succ l hj =>
      rw [Nat.add_succ,Lead,map_mul,u.zero,zero_mul,prodD d]
      refine ⟨rfl,?_⟩
      have h:=ih u.diff v
      rw [Nat.add_succ,←Nat.succ_add] at h
      have f:=h.add d (hj u v.diff)
      convert f using 1
      push_cast
      ring

lemma Lead.pow (d : Law D) (u : Lead D φ n x a) (k : ℕ) :
    Lead D φ (n*k) (x^k) (a^k) := by
  induction k with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero,Lead,map_one]
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ]
    exact ih.mul d u

end
end Three.IsoOrder
