module

public import ThreeBody.SpaceRarityJoinProof
public import ThreeBody.SpaceRarityJoinPartial
public import ThreeBody.SpaceRarityJoinP
public import ThreeBody.SpaceRarityJoinS
public import ThreeBody.SpaceRarityJoinU
public import ThreeBody.SpaceRarityJoinV
public import ThreeBody.SpaceRarityJoinW

/-! # The integer rows and their height budgets -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Rarity.Arc TestZero

def dataSet : Dataset := ⟨P,S,U,V,W⟩
def limits : Sizes := ⟨⟨401,6750⟩,⟨400,8450⟩⟩

set_option maxRecDepth 8192 in
lemma measured : dataSet.measured limits=true := by decide +kernel

theorem enough (e : Expr) (h : e ∈ required) : limits.work e ≤ 128233000 := by
  have hq : required.all (fun x => decide (limits.work x ≤ 128233000))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hq e h)

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
