import IsoPoleFinal

/-! A prescribed leading Taylor coefficient after specialization. A zero coefficient is allowed. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


def Lead (D : R → R) (φ : R →+* K) : ℕ → R → K → Prop
  | 0, x, a => φ x=a
  | n+1, x, a => φ x=0 ∧ Lead D φ n (D x) (((n:K)+1)*a)

lemma exact₀ (D : R → R) (φ : R →+* K) (x : R) : Lead D φ 0 x (φ x) := rfl

lemma Lead.zero (u : Lead D φ (n+1) x a) : φ x=0 := (show _ ∧ _ from u).1

lemma Lead.diff (u : Lead D φ (n+1) x a) :
    Lead D φ n (D x) (((n:K)+1)*a) := (show _ ∧ _ from u).2

lemma Lead.unique [CharZero K] (u : Lead D φ n x a) (v : Lead D φ n x b) : a=b := by
  induction n generalizing x a b with
  | zero => rw [Lead] at u v;exact u.symm.trans v
  | succ k ih =>
    have n : (k:K)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
    exact mul_left_cancel₀ n (ih u.diff v.diff)

lemma Lead.lower (u : Lead D φ (n+1) x a) : Lead D φ n x 0 := by
  induction n generalizing x a with
  | zero => exact u.zero
  | succ k ih =>
    rw [Lead,mul_zero]
    exact ⟨u.zero,ih u.diff⟩

lemma Lead.below (u : Lead D φ n x a) (j : m<n) : Lead D φ m x 0 := by
  induction n generalizing a with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j) with rfl|e
    · exact u.lower
    exact ih u.lower e

lemma Lead.add (d : Law D) (u : Lead D φ n x a) (v : Lead D φ n y b) :
    Lead D φ n (x+y) (a+b) := by
  induction n generalizing x a y b with
  | zero => rw [Lead] at *;rw [map_add,u,v]
  | succ k ih =>
    rw [Lead,map_add,u.zero,v.zero,add_zero,d.add,mul_add]
    exact ⟨rfl,ih u.diff v.diff⟩

lemma Lead.sub (d : Law D) (u : Lead D φ n x a) (v : Lead D φ n y b) :
    Lead D φ n (x-y) (a-b) := by
  induction n generalizing x a y b with
  | zero => rw [Lead] at *;rw [map_sub,u,v]
  | succ k ih =>
    rw [Lead,map_sub,u.zero,v.zero,sub_self,d.sub,mul_sub]
    exact ⟨rfl,ih u.diff v.diff⟩

end
end Three.IsoOrder
