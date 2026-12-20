import OffsetRankTableB

/-! Independence of the projected and full offset vectors, conditional only on the raw enclosures. -/
namespace Three.OffsetRank
noncomputable section
open Finset

def keep : Fin 8 → Fin 12 := ![0,1,2,3,4,5,7,8]

def project : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun z := z ∘ keep
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tilted : (∃ X, boxes aL aH X) ∧
    (∀ X, boxes aL aH X → LinearIndependent ℝ X) ∧
    (∀ Y : Fin 8 → Fin 12 → ℝ, boxes aL aH (project ∘ Y) → LinearIndependent ℝ Y) :=
  ⟨inhabited aOrder, fun _ h => certify aBound aTest h,
    fun _ h => LinearIndependent.of_comp project (certify aBound aTest h)⟩

theorem scalene : (∃ X, boxes bL bH X) ∧
    (∀ X, boxes bL bH X → LinearIndependent ℝ X) ∧
    (∀ Y : Fin 8 → Fin 12 → ℝ, boxes bL bH (project ∘ Y) → LinearIndependent ℝ Y) :=
  ⟨inhabited bOrder, fun _ h => certify bBound bTest h,
    fun _ h => LinearIndependent.of_comp project (certify bBound bTest h)⟩

end
end Three.OffsetRank
