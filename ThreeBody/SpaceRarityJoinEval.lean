module

public import ThreeBody.SpaceRarityJoinMode
public import ThreeBody.SpaceRarityJoinSource

/-! # Balanced evaluations and checks modulo an arbitrary integer -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

open Place.Strip
/-- Group adjacent coefficients for balanced, exact integer evaluation. -/
def pairUp (x : ℤ) : Row → Row
  | [] => []
  | [a] => [a]
  | a::b::l => (a+x*b)::pairUp x l

def foldAt (x : ℤ) (l : Row) : ℕ → ℤ
  | 0 => Place.Strip.evaluate x l
  | n+1 => foldAt (x*x) (pairUp x l) n

lemma pair_value (x : ℤ) (l : Row) :
    Place.Strip.evaluate (x*x) (pairUp x l)=Place.Strip.evaluate x l := by
  induction l using pairUp.induct with
  | case1 => rfl
  | case2 a => simp [pairUp,Place.Strip.evaluate]
  | case3 a b l ih =>
    simp only [pairUp,Place.Strip.evaluate,Int.cast_id,ih]
    ring

lemma fold_value (x : ℤ) (l : Row) (n : ℕ) :
    foldAt x l n=Place.Strip.evaluate x l := by
  induction n generalizing x l with
  | zero => rfl
  | succ n ih => rw [foldAt,ih,pair_value]

def number (i : ℕ) : ℤ := (2^i:ℕ)
def sample (i : ℕ) (l : Row) : ℤ := foldAt (number i) l 9

lemma sample_eq (i : ℕ) (l : Row) : sample i l=(source l).eval (number i) := by
  rw [sample,fold_value,source_eval]

/-- Reduce after products. The modulus need not be prime or positive. -/
def residue (m : ℤ) : Mode ℤ :=
  ⟨Int.ofNat,Neg.neg,(· + ·),(· - ·),fun a b => a*b%m⟩

lemma reduction (m : ℤ) :
    Tracks (ordinary ℤ) (residue m) (Int.ModEq m) := by
  refine ⟨fun _ => Int.ModEq.refl _,fun h => h.neg,fun h g => h.add g,
    fun h g => h.sub g,?_⟩
  intro x y z w hx hz
  exact (hx.mul hz).trans (Int.mod_modEq _ _).symm

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
