module

public import ThreeBody.SpatialFareyExamples

/-! # Checked rational mass examples -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


set_option maxHeartbeats 3600000
set_option maxRecDepth 7000

def binary128 : Box :=
  ⟨11098645009594415916296279866918171242923, 196895317108249863757835758106354720083,
   16415500773247671175209911989886971943676, 291218903518875121668237873545573635609⟩

lemma binary128_check : binary128.check (2^128)=true ∧ binary128.bits=256 := by
  decide +kernel

theorem binary128_cost (hg : 0<G) : Possible G (2^128) (1/(2:ℝ)^n) ↔ 256≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  rw [←binary128_check.2]
  exact (Box.checked h binary128_check.1).cost h hg

def binary256 : Box :=
  ⟨6169126020719347233605077218317731241256321573822483453558311215453634205046039, 109443271956193501319619494458631470545238057736957323388213216252852955030671,
   687056299043332627265548426391163046065121450922836763770089676673044962676116, 12188710221330078563702520614175651137970940209366505470009257529491489306765⟩

lemma binary256_check : binary256.check (2^256)=true ∧ binary256.bits=510 := by
  decide +kernel

theorem binary256_cost (hg : 0<G) : Possible G (2^256) (1/(2:ℝ)^n) ↔ 510≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  rw [←binary256_check.2]
  exact (Box.checked h binary256_check.1).cost h hg

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
