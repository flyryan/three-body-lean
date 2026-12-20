import FastZoneSum

/-! Elimination would give a quotient with a nonzero integer rate. -/
namespace Three.FastZone
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {k n : ℕ} {c : Fin k → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {x : ℝ → Block k} {a : ℕ → Code k}

def lower (m : Data) (c : Fin k → ℝ) (a : ℕ → Code k) (n i : ℕ) :=
  a (n+1) * (slope m c (a i) + C ((i:ℝ)+1) * a (i+1)) -
    slope m c (a (n+1)) * a i

lemma cancel (r : Block k) (a : ℕ → Code k) (n : ℕ) (t : ℝ) :
    series (lower m c a n) n t r =
      value r (a (n+1))*rate m c a (n+1) t r -
        value r (slope m c (a (n+1)))*series a (n+1) t r := by
  have b (j : ℕ) :
      value r (lower m c a n j)*t^j =
        value r (a (n+1))*(value r (slope m c (a j))*t^j) +
        value r (a (n+1))*(value r (a (j+1))*((j:ℝ)+1)*t^j) -
        value r (slope m c (a (n+1)))*(value r (a j)*t^j) := by
    simp only [lower,map_sub,map_mul,map_add,literal]
    ring
  simp only [series,rate,Finset.sum_range_succ _ (n+1),b,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem drop (u : Runs m S c I x) (o : IsOpen I) (s : Silent a (n+1) I x) :
    Silent (lower m c a n) n I x := by
  intro t w
  rw [cancel, silent_rate u o s w, s t w]
  ring

theorem leading (y : FastHead.Rigid m S c) (j : Vanishes S (lower m c a n n)) :
    Vanishes S (a (n+1)) := by
  by_contra v
  have u := (y (d:=-((n:ℝ)+1)) (slopes m c (a n)) (slopes m c (a (n+1))) (by
    intro r e
    have i := j r e
    simp only [lower,map_sub,map_mul,map_add,literal] at i
    linear_combination i) v).1
  exact (neg_ne_zero.mpr (by positivity)) u

end
end Three.FastZone
