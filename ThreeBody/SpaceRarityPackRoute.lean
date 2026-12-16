module

public import ThreeBody.SpaceRarityPackTable
public import ThreeBody.SpaceRarityPrimeDegree

/-! # Frobenius action and certified iteration -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

/-- A subchain of the Frobenius orbit from packed row `a` to `b`. -/
def route (p n : ℕ) (ts : List ℕ) (a b : ℕ) : List ℕ → Bool
  | [] => a == b
  | v::l => passes limit n v && agrees p (action ts a) v && route p n ts v b l

variable {K : Type} [Field K] [CharP K p] {x z : K} {ts : List ℕ}

lemma value_power (x : K) (hp : p.Prime) (n a : ℕ) :
    value (x^p) n a = (value x n a)^p := by
  let : ExpChar K p := .prime hp
  induction n generalizing a with
  | zero => simp [value,read,zero_pow hp.ne_zero]
  | succ n ih =>
    have ht : (↑(a%base) : K)^p = (↑(a%base) : K) :=
      map_natCast (frobenius K p) (a%base)
    have : Fact p.Prime := ⟨hp⟩
    unfold value at *
    rw [read,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,ih,
      eval₂_add,eval₂_C,eval₂_mul,eval₂_X,add_pow_char _ _ p,mul_pow,Nat.coe_castRingHom,ht]

lemma jump (hp : p.Prime) (h₁ : p≤limit) (h₂ : n≤limit)
    (ht : Powers p x 1 ts) (hl : ts.length=n) (ha : passes limit n a=true)
    (hb : passes limit n b=true) (he : agrees p (action ts a) b=true) :
    (value x n a)^p=value x n b := by
  subst n
  have hh := action_ok ht ha
  have hv := hh.match (input x h₂ hb) h₁
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂) (by decide)) he
  rwa [one_mul,value_power x hp] at hv

theorem travel {l : List ℕ} (hp : p.Prime) (h₁ : p≤limit) (h₂ : n≤limit)
    (ht : Powers p x 1 ts) (hl : ts.length=n) (ha : passes limit n a=true)
    (ok : route p n ts a b l=true) :
    (fun y : K => y^p)^[l.length] (value x n a) = value x n b := by
  induction l generalizing a with
  | nil =>
    simp only [route,beq_iff_eq] at ok
    rw [ok,List.length_nil,Function.iterate_zero_apply]
  | cons v l ih =>
    simp only [route,Bool.and_eq_true] at ok
    rw [List.length_cons,Function.iterate_succ_apply]
    exact (congrArg ((fun y : K => y^p)^[l.length])
      (jump hp h₁ h₂ ht hl ha ok.1.1 ok.1.2)).trans (ih ok.1.1 ok.2)

omit [CharP K p] in
lemma start (x : K) (h₂ : n≤limit) (ha : passes limit n base=true) :
    value x n base=x := by
  have hx : SmallRow x base x := by simpa using mono x (n:=1) (by decide)
  exact Represents.same (input x h₂ ha) hx (by decide) (by decide) rfl

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
