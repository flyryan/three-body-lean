module

public import ThreeBody.SpaceRarityPackRoute
public import ThreeBody.SpaceRarityStrip

/-! # Reducing the input polynomial and building the power basis -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

open Place.Strip

def modulus (p : ℕ) : Row → ℕ
  | [] => 0
  | i::l => (i%(p:ℤ)).toNat + base*modulus p l

variable {K : Type} [Field K] [CharP K p] {x : K}

lemma modulus_ok (hp : 0<p) (h₁ : p≤limit) (x : K) (f : Row) :
    value x f.length (modulus p f) = Place.Strip.evaluate x f := by
  induction f with
  | nil => simp [value,read,Place.Strip.evaluate]
  | cons i l ih =>
    have hn : (p:ℤ)≠0 := by omega
    have hh := Int.emod_nonneg i hn
    have h := Int.emod_lt i hn
    have hb : (i%(p:ℤ)).toNat < base := by
      have hs : limit < base := by decide
      omega
    have hc : ((i%(p:ℤ)).toNat : K) = (i:K) := by
      have he := congrArg (fun a : ℤ => (a:K)) (Int.emod_add_mul_ediv i p)
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero (R:=K) p,
        zero_mul,add_zero] at he
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
      exact he
    unfold value at *
    rw [List.length_cons,modulus,read,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hb,zero_add,eval₂_add,eval₂_C,
      eval₂_mul,eval₂_X,ih,Nat.coe_castRingHom,hc,Place.Strip.evaluate,mul_comm]

lemma from_root {f : Row} (hp : 0<p) (h₁ : p≤limit) (hn : f.length≤limit)
    (hx : Place.Strip.evaluate x f=0) (he : passes limit f.length (modulus p f)=true) :
    SmallRow x (modulus p f) 0 := by
  have hi := input x hn he
  rwa [modulus_ok hp h₁ x f,hx] at hi

def basis (p n m h q : ℕ) (l : List Step) :=
  (1+l.length == n) && seed p n m h q && ladder p n m h 1 l

def table (l : List Step) := 1 :: l.map Prod.fst

theorem table_ok {q : ℕ} {l : List Step} (h₁ : p≤limit) (hn : n≤limit)
    (hm : SmallRow x m 0) (ok : basis p n m h q l=true) :
    Powers p x 1 (table l) ∧ (table l).length=n ∧ SmallRow x h (x^p) := by
  simp only [basis,Bool.and_eq_true,beq_iff_eq] at ok
  have hh := seed_ok h₁ hn hm ok.1.2
  exact ⟨ladder_ok h₁ hn hm hh (row_one x) ok.2,by simpa [table,Nat.add_comm] using ok.1.1,hh⟩

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
