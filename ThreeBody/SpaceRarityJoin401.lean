module

public import ThreeBody.SpaceRarityJoinP
public import ThreeBody.SpaceRarityPack1733
public import ThreeBody.SpatialCriticalResidues
public import Mathlib.Data.ZMod.Basic

/-! # An isolated real zero of an irreducible polynomial of degree 401 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Polynomial

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def lower : ℤ := 940067457398095999514866382051129694727181512941759035460198736226401795385244006778349565338487109610432511723362408084947203742011100889904767910828
def upper : ℤ := lower+1
def denom : ℤ := 10^150

lemma mod71 : P.map (fun z => z%71) = Mod71.full := by decide +kernel

lemma lead71 : (Place.Strip.leading P : ZMod 71) ≠ 0 := by
  intro h
  have h₁ := (CharP.intCast_eq_zero_iff (ZMod 71) 71 _).mp h
  exact (by decide +kernel : ¬ (↑(71:ℕ) : ℤ) ∣ Place.Strip.leading P) h₁

lemma residue : P.map (fun z => z%1733) = Mod1733.full := by decide +kernel

lemma constant : P.headD 0 ≠ 0 := by decide +kernel

lemma sign : Place.Strip.changes lower upper denom P := by
  unfold Place.Strip.changes
  decide +kernel

theorem root : ∃ r, Place.Strip.Contains lower upper denom r ∧ Place.Strip.evaluate r P=0 :=
  Place.Strip.root_between sign

theorem root_degree {r : ℝ} (h : Place.Strip.evaluate r P=0) :
    IsAlgebraic ℚ r ∧ (minpoly ℚ r).natDegree=401 := by
  have hp : Nat.Prime 1733 := Mod1733.field_prime
  have he : ¬(↑(1733:ℕ) : ℤ) ∣ Place.Strip.leading P := by decide +kernel
  have hi : P.length-1=401 := by rw [length_P]
  rw [← hi]
  refine Place.Strip.exact_degree hp he constant ?_ h
  intro K _ _ x hx
  have hy := Place.Strip.residues (p:=1733) x P
  change Place.Strip.evaluate x (P.map (fun z => z%1733))=Place.Strip.evaluate x P at hy
  rw [residue,hx] at hy
  rw [hi]
  exact Mod1733.full_period x hy

theorem polynomial : Irreducible (Place.Strip.poly P) ∧ (Place.Strip.poly P).natDegree=401 := by
  obtain ⟨r,_,he⟩ := root
  have hi : P.length-1=401 := by rw [length_P]
  rw [← hi]
  exact Place.Strip.irreducible_at constant he (by rw [hi];exact root_degree he)

theorem irreducible : Irreducible (Place.Strip.poly P) := polynomial.1
theorem degree : (Place.Strip.poly P).natDegree=401 := polynomial.2

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
