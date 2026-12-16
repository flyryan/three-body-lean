module

public import ThreeBody.SpaceRarityPackRead

/-! # Verified packed addition and multiplication in a residue field -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

lemma Small.add {P Q : ℕ[X]} (hp : Small a P) (hq : Small b Q) : Small (a+b) (P+Q) := by
  intro i
  rw [coeff_add]
  exact Nat.add_le_add (hp i) (hq i)

lemma Small.scale {P : ℕ[X]} (m : ℕ) (hp : Small a P) : Small (m*a) (C m*P) := by
  intro i
  rw [coeff_C_mul]
  exact Nat.mul_le_mul_left m (hp i)

lemma Small.times {P Q : ℕ[X]} (hp : Small a P) (hq : Small b Q)
    (hn : P.natDegree≤n) (hm : Q.natDegree≤m) :
    Small ((n+m+1)*(a*b)) (P*Q) := by
  intro i
  by_cases hi : n+m < i
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hn hm) |>.trans_lt hi)]
    exact Nat.zero_le _
  rw [coeff_mul]
  have hh : (∑ z ∈ Finset.antidiagonal i, P.coeff z.1*Q.coeff z.2) ≤
      ∑ _z ∈ Finset.antidiagonal i, a*b :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hp j.1) (hq j.2)
  rw [Finset.sum_const,Finset.Nat.card_antidiagonal,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (by omega))

variable {K : Type} [Field K] {x u v : K}

/-- A coefficient array of bounded width, with its value at x. -/
def Represents (x : K) (k n a : ℕ) (u : K) :=
  ∃ P : ℕ[X], Small k P ∧ P.natDegree≤n ∧ P.eval base=a ∧
    P.eval₂ (Nat.castRingHom K) x=u

def value (x : K) (n a : ℕ) := (read n a).eval₂ (Nat.castRingHom K) x

lemma signify (x : K) (hk : k<base) (ha : passes k n a=true) :
    Represents x k n a (value x n a) := by
  obtain ⟨he,hd,hc⟩ := read_bounds hk ha
  exact ⟨_,hc,hd,he,rfl⟩

lemma Represents.plus (ha : Represents x h n a u) (hb : Represents x k m b v) :
    Represents x (h+k) (max n m) (a+b) (u+v) := by
  obtain ⟨P,h₁,h₂,rfl,rfl⟩ := ha
  obtain ⟨Q,h₃,h₄,rfl,rfl⟩ := hb
  exact ⟨_,h₁.add h₃,(natDegree_add_le _ _).trans (max_le_max h₂ h₄),eval_add,eval₂_add _ _⟩

lemma Represents.product (ha : Represents x h n a u) (hb : Represents x k m b v) :
    Represents x ((n+m+1)*(h*k)) (n+m) (a*b) (u*v) := by
  obtain ⟨P,h₁,h₂,rfl,rfl⟩ := ha
  obtain ⟨Q,h₃,h₄,rfl,rfl⟩ := hb
  exact ⟨_,h₁.times h₃ h₂ h₄,natDegree_mul_le.trans (Nat.add_le_add h₂ h₄),eval_mul,
    eval₂_mul _ _⟩

lemma Represents.scale (j : ℕ) (ha : Represents x h n a u) :
    Represents x (j*h) n (j*a) ((j:K)*u) := by
  obtain ⟨P,h₁,h₂,rfl,rfl⟩ := ha
  refine ⟨_,h₁.scale j,natDegree_mul_le.trans (by simpa using h₂),?_,?_⟩
  · rw [eval_mul,eval_C]
  simp

lemma Represents.same (ha : Represents x h n a u) (hb : Represents x k m b v)
    (hh : h<base) (hk : k<base) (he : a=b) : u=v := by
  obtain ⟨P,h₁,_,rfl,rfl⟩ := ha
  obtain ⟨Q,h₃,_,rfl,rfl⟩ := hb
  rw [read_injective h₁ h₃ hh hk he]

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
