module

public import ThreeBody.SpaceRarityPackMask

/-! # Uniqueness of a natural polynomial from one evaluation without carries -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

/-- Interpretation of the low n digits, least significant coefficient first. -/
def read : ℕ → ℕ → ℕ[X]
  | 0,_ => 0
  | n+1,a => C (a%base)+read n (a/base)*X

def Small (k : ℕ) (P : ℕ[X]) := ∀ i, P.coeff i ≤ k

lemma read_bounds (hk : k<base) (ha : passes k n a=true) :
    (read n a).eval base=a ∧ (read n a).natDegree≤n ∧ Small k (read n a) := by
  induction n generalizing a with
  | zero => simp [read,Small,passes_nil ha]
  | succ n ih =>
    obtain ⟨he,hd,hc⟩ := ih (rest hk ha)
    rw [read]
    refine ⟨?_,?_,?_⟩
    · rw [eval_add,eval_C,eval_mul,eval_X,he,mul_comm,Nat.mod_add_div]
    · exact (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by rw [natDegree_X];omega)))
    intro i
    cases i with
    | zero => simpa using front hk ha
    | succ i => simpa [coeff_C] using hc i

lemma head_digit {P : ℕ[X]} (h : Small k P) (hk : k<base) :
    P.eval base%base=P.coeff 0 ∧ P.eval base/base=P.divX.eval base := by
  have he : P.eval base=P.coeff 0+base*P.divX.eval base := by
    have ha := congrArg (Polynomial.eval base) (divX_mul_X_add P)
    rw [eval_add,eval_mul,eval_X,eval_C] at ha
    rw [←ha,add_comm,mul_comm]
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((h 0).trans_lt hk),
    Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt ((h 0).trans_lt hk),zero_add]
  exact ⟨rfl,rfl⟩

lemma read_injective {P Q : ℕ[X]} (hp : Small a P) (hq : Small b Q)
    (ha : a<base) (hb : b<base) (he : P.eval base=Q.eval base) : P=Q := by
  ext i
  induction i generalizing P Q with
  | zero => rw [←(head_digit hp ha).1,←(head_digit hq hb).1,he]
  | succ i ih =>
    rw [←coeff_divX,←coeff_divX]
    apply ih (fun j => by rw [coeff_divX];exact hp _) (fun j => by rw [coeff_divX];exact hq _)
    rw [←(head_digit hp ha).2,←(head_digit hq hb).2,he]

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
