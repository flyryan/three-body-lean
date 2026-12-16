module

public import ThreeBody.SpatialFareyRound

/-! # A terminating search for the two fractions defining the measurement limit -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}

def run (D : ℕ) : ℕ → Box → Box × List ℕ
  | 0, B => (B,[])
  | n+1, B =>
    if D<B.u+B.v then (B,[]) else
    let t := B.round D
    let r := run D n t.1
    (r.1,t.2++r.2)

theorem run_bound (D n : ℕ) (B : Box) :
    (run D n B).2.length ≤ n*(2*width D) := by
  induction n generalizing B with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    by_cases h : D<B.u+B.v
    · rw [ite_eq_left h]
      exact Nat.zero_le _
    rw [ite_eq_right h]
    simp only [List.length_append,round_count]
    rw [Nat.succ_mul n (2*width D)]
    have := ih (B.round D).1
    omega

theorem run_ok (h : Diagram d a b c) (z : Bracket D d B) (g : Ahead D d B)
    (hf : D<2^n*B.u) : Ready D d (run D n B).1 := by
  induction n generalizing B with
  | zero =>
    rw [pow_zero,one_mul] at hf
    exact ⟨z,lt_of_lt_of_le hf (Nat.le_add_right _ _)⟩
  | succ n ih =>
    rw [run]
    by_cases e : D<B.u+B.v
    · rw [ite_eq_left e]
      exact ⟨z,e⟩
    rw [ite_eq_right e]
    let C := (B.round D).1
    change Ready D d (run D n C).1
    obtain ⟨hc,ha,hm⟩ := round_ok z h g
    by_cases hz : D<C.u+C.v
    · have hr : (run D n C).1=C := by cases n <;> simp [run,hz]
      rw [hr]
      exact ⟨hc,hz⟩
    rw [pow_succ,mul_assoc] at hf
    exact ih hc ha (hf.trans_le (Nat.mul_le_mul_left _ (hm (le_of_not_gt hz))))

end Box

def start : Box := ⟨56,1,57,1⟩

lemma initial (h : Diagram d a b c) (hd : 0<D) :
    Box.Bracket D d start ∧ Box.Ahead D d start := by
  have ht : d<56+1/2 := h.threshold.2.trans (by norm_num [qo])
  refine ⟨⟨⟨by decide,by decide,by decide⟩,hd,hd,by decide +kernel,?_,?_⟩,?_⟩
  · simpa [start,Box.left] using h.order.1
  · norm_num [start,Box.right];linarith
  intro _
  norm_num [start,Box.center]
  linarith only [ht]

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
