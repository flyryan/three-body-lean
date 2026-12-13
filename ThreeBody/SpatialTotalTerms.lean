module

public import ThreeBody.SpatialFiniteAnswer

/-! # Bounding total coefficient counts for an exhaustive search -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

abbrev Trial (P : Plan) := Bool × Fin (P.steps+1) × Fin (P.nodes+1)

def Trial.good (v : Trial P) (M : Masses) (e : ℝ) (I : Sphere) (T ε : ℝ) :=
  Certain M e I T ε v.1 v.2.1 P.bits (left P.nodes v.2.2) (right P.nodes v.2.2)

def Trial.terms (v : Trial P) :=
  2 * ((v.2.1.val+1) * tightTerms P.bits (v.2.1.val+1))

lemma trial_count (P : Plan) : Fintype.card (Trial P) = P.trials := by
  simp [Trial,Plan.trials,mul_assoc]

lemma complete {P : Plan} (h : Planned P M e A T ε) :
    ∃ v : Trial P, Trial.good v M e A T ε := by
  obtain ⟨back,m,hm,k,hk,hc⟩ := h
  exact ⟨(back,⟨m,Nat.lt_succ_of_le hm⟩,⟨k,Nat.lt_succ_of_le hk⟩),hc⟩

theorem all_terms (P : Plan) : (∑ v : Trial P, Trial.terms v) ≤ P.cost := by
  let W := 2 * ((P.steps+1) * tightTerms P.bits (P.steps+1))
  have h (v : Trial P) : Trial.terms v ≤ W :=
    Nat.mul_le_mul_left 2 (cost_le (Nat.le_of_lt_succ v.2.1.isLt))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
  rw [Finset.sum_const,Finset.card_univ,trial_count,smul_eq_mul] at hs
  exact hs.trans_eq (by simp only [Plan.cost,W,mul_assoc])

/-- Both endpoints are recomputed from scratch in every trial. Count complete
26-entry coefficients. The internal arithmetic cost per term is separate. -/
theorem count_before_run (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (T : ℝ) (hε : 0 < ε) :
    let P := flightBudget M X V x y i T ε
    (∃ v : Trial P, Trial.good v M (M.energyOf X V) (starting M X V i) T ε) ∧
      (∑ v : Trial P, Trial.terms v) ≤ P.cost :=
  ⟨complete (before_flight hi h T hε),all_terms _⟩

end Horizon

end ThreeBody.Space
