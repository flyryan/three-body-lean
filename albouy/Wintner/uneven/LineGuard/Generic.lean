module

public import LineGuard.Recover
public import LineGuard.Rational
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

open IntermediateField Edges

namespace Centrality

variable {x y l b c d : ℝ}

private lemma recover_mem {K : IntermediateField ℚ ℝ}
    (p : Centrality x y l 195 b c d) (hx : x∈K) (hy : y∈K) (hl : l∈K) :
    b∈K ∧ c∈K ∧ d∈K := by
  obtain ⟨e,f,g⟩ := p.recover_all
  have h₁ : (1:ℝ)∈K := K.one_mem
  have h₂ : (2:ℝ)∈K := K.natCast_mem 2
  have h₄ : (4:ℝ)∈K := K.natCast_mem 4
  have ha : (195:ℝ)∈K := K.natCast_mem 195
  have hp : (form x y).pf ∈ K := by
    dsimp [pf,form]
    repeat' first | assumption | apply K.div_mem | apply K.mul_mem | apply K.sub_mem | apply K.add_mem
  have hw : (form x y).origin x y l 195 ∈ K := by
    unfold origin
    apply K.div_mem
    · apply K.sub_mem _ (K.mul_mem hp ha)
      dsimp [form]
      repeat' first | assumption | apply K.div_mem | apply K.mul_mem | apply K.sub_mem | apply K.add_mem
    · dsimp [den,form]
      repeat' first | assumption | apply K.div_mem | apply K.mul_mem | apply K.sub_mem | apply K.add_mem
  rw [e,f,g]
  dsimp only [B,C,D]
  refine ⟨K.div_mem ?_ hp,K.div_mem ?_ hp,K.div_mem ?_ hp⟩
  all_goals
    dsimp [form]
    repeat' first | assumption | apply K.div_mem | apply K.mul_mem | apply K.sub_mem | apply K.add_mem | apply K.neg_mem

theorem generic (p : Centrality x y l 195 b c d)
    (hm : AlgebraicIndependent ℚ ![b/195,c/195,d/195]) :
    AlgebraicIndependent ℚ ![x,y,l] := by
  apply parameters hm
  let K := adjoin ℚ (Set.range ![x,y,l])
  have h := p.recover_mem (K:=K) (subset_adjoin ℚ _ ⟨0,rfl⟩)
    (subset_adjoin ℚ _ ⟨1,rfl⟩) (subset_adjoin ℚ _ ⟨2,rfl⟩)
  intro i
  have ha : (195:ℝ)∈K := K.natCast_mem 195
  fin_cases i
  · exact K.div_mem h.1 ha
  · exact K.div_mem h.2.1 ha
  · exact K.div_mem h.2.2 ha

end Centrality

end LineGuard
