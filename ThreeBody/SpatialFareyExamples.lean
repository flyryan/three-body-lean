module

public import ThreeBody.SpatialFareyMediants

/-! # Checked rational mass examples -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


set_option maxHeartbeats 3600000
set_option maxRecDepth 7000

def hundred : Box :=
  ⟨4904, 87,
   1071, 19⟩

lemma hundred_check : hundred.check (100)=true ∧ hundred.bits=12 := by
  decide +kernel

theorem hundred_cost (hg : 0<G) : Possible G (100) (1/(2:ℝ)^n) ↔ 12≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  rw [←hundred_check.2]
  exact (Box.checked h hundred_check.1).cost h hg

def million : Box :=
  ⟨5660049, 100412,
   56142047, 995987⟩

lemma million_check : million.check (1000000)=true ∧ million.bits=38 := by
  decide +kernel

theorem million_cost (hg : 0<G) : Possible G (1000000) (1/(2:ℝ)^n) ↔ 38≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  rw [←million_check.2]
  exact (Box.checked h million_check.1).cost h hg

def binary53 : Box :=
  ⟨456972725671439673, 8106916623886813,
   67858095710387038, 1203835356632141⟩

lemma binary53_check : binary53.check (2^53)=true ∧ binary53.bits=104 := by
  decide +kernel

theorem binary53_cost (hg : 0<G) : Possible G (2^53) (1/(2:ℝ)^n) ↔ 104≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  rw [←binary53_check.2]
  exact (Box.checked h binary53_check.1).cost h hg

def binary64 : Box :=
  ⟨48527432206033944789, 860900059817781140,
   1017026577192594651170, 18042542152735422091⟩

lemma binary64_check : binary64.check (2^64)=true ∧ binary64.bits=125 := by
  decide +kernel

theorem binary64_cost (hg : 0<G) : Possible G (2^64) (1/(2:ℝ)^n) ↔ 125≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  rw [←binary64_check.2]
  exact (Box.checked h binary64_check.1).cost h hg

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
