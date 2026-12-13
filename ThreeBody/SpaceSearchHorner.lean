module

public import ThreeBody.SpaceSearchProduce

/-! # Exact Horner probes and a three-way rational clock comparison -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

/-- Evaluate n coefficients starting at index m, with no floating-point operations. -/
def horner (v : ℕ → ℚ) (z : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n+1, m => z * horner v z n (m+1) + v m

lemma horner_sum (v : ℕ → ℚ) (z : ℚ) (n m : ℕ) :
    horner v z n m = ∑ i ∈ Finset.range n, z^i * v (m+i) := by
  induction n generalizing m with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,one_mul,Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show m+1+i = m+(i+1) by omega,pow_succ']
    ring

def evaluate (o : Oracle) (b : Box) (z : ℚ) (i : Coord) : ℚ :=
  horner (fun m => o.coeff b.k m i) z b.N 0

lemma evaluate_eq (o : Oracle) (b : Box) (z : ℚ) : evaluate o b z = value o b z := by
  funext i
  simp only [evaluate,horner_sum,Nat.zero_add,value]

def probe (o : Oracle) (b : Box) (z : ℚ) : ℚ :=
  evaluate o b z (.inr 0) - o.time b.k * evaluate o b z (.inr 1)

lemma probe_eq (o : Oracle) (b : Box) (z : ℚ) : probe o b z = residual o b z := by
  simp only [probe,evaluate_eq,residual]

/-- An inconclusive comparison selects the central half as a proposal.
Acceptance always requires independent strict tests at both endpoints. -/
def direction (o : Oracle) (b : Box) : Ordering :=
  let r := probe o b b.mid
  let e := margin o b
  if e < r then .lt else if r < -e then .gt else .eq

lemma direction_lt {o : Oracle} {b : Box}
    (h : (margin o b:ℝ) < (residual o b b.mid:ℝ)) :
    direction o b = .lt := by
  simp [direction,probe_eq,Rat.cast_lt.mp h]

lemma direction_gt {o : Oracle} {b : Box}
    (h : (residual o b b.mid:ℝ) < -(margin o b:ℝ)) (he : 0 ≤ (margin o b:ℝ)) :
    direction o b = .gt := by
  have h₁ : residual o b b.mid < -margin o b := by exact_mod_cast h
  have h₂ : ¬ margin o b < residual o b b.mid := by
    exact_mod_cast (show ¬ (margin o b:ℝ) < (residual o b b.mid:ℝ) by linarith)
  simp [direction,probe_eq,h₁,h₂]

lemma direction_eq {o : Oracle} {b : Box}
    (h : |(residual o b b.mid:ℝ)| ≤ (margin o b:ℝ)) :
    direction o b = .eq := by
  have h₁ : |residual o b b.mid| ≤ margin o b := by exact_mod_cast h
  simp [direction,probe_eq,(abs_le.mp h₁).1.not_gt,(abs_le.mp h₁).2.not_gt]

end Search

end ThreeBody.Space
