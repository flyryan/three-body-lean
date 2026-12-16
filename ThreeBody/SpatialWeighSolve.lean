module

public import ThreeBody.SpatialWeighPhysical

/-! # A rational solver with a verified impossibility answer -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


namespace Rational
variable {r α : Data} {G : ℝ}

lemma valid_iff (r : Data) : valid r ↔ Admissible (lift r) := by
  simp only [valid,Admissible,Positive,lift,and_assoc]
  norm_cast

def good (m : Data) := 0 < m.1 ∧ 0 < m.2.1 ∧ 0 < m.2.2

instance good_dec (m : Data) : Decidable (good m) := by unfold good; infer_instance

lemma good_iff (m : Data) : good m ↔ Positive (lift m) := by
  simp only [good,Positive,lift]
  norm_cast

inductive Answer where
  | outside
  | impossible
  | solved (parameters : Data)
  deriving Repr, DecidableEq

/-- No search and no integration. The output lists G times the three masses. -/
def run (r α : Data) : Answer :=
  if valid r then
    let m := read r (adjusted r α)
    if good m then .solved m else .impossible
  else .outside

def Verdict (G : ℝ) (r α : Data) : Answer → Prop
  | .outside => ¬ Admissible (lift r)
  | .impossible => Admissible (lift r) ∧ ¬∃ M : Masses, M.G=G ∧ Fits M (lift r) (lift α)
  | .solved m => Admissible (lift r) ∧
      (∃! M : Masses, M.G=G ∧ Fits M (lift r) (lift α)) ∧
      ∀ N : Masses, Fits N (lift r) (lift α) ↔ Parameters N = lift m

theorem sound (r α : Data) (hg : 0 < G) : Verdict G r α (run r α) := by
  unfold run
  split
  · rename_i h
    have ha := (valid_iff r).mp h
    have he := exact_formula h α
    dsimp only
    split
    · rename_i hm
      refine ⟨ha,(possible ha hg).mpr ?_,?_⟩
      · rw [←he]
        exact (good_iff _).mp hm
      intro N
      rw [compatible ha,he,eq_comm]
    rename_i hm
    refine ⟨ha,?_⟩
    rintro ⟨N,_,hn⟩
    apply hm
    rw [good_iff,he,(compatible ha).mp hn]
    exact Parameters.positive N
  rename_i h
  exact fun he => h ((valid_iff r).mpr he)

end Rational

end ThreeBody.Space.Weighing
