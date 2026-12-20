import FastPivotDegree

/-! The total derivative of a polynomial in the common time. -/
namespace Three.FastZone
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {k n : ℕ} {c : Fin k → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {x : ℝ → Block k} {a : ℕ → Code k}

def series (a : ℕ → Code k) (n : ℕ) (t : ℝ) (r : Block k) :=
  ∑ i ∈ Finset.range (n+1), value r (a i)*t^i

def rate (m : Data) (c : Fin k → ℝ) (a : ℕ → Code k) (n : ℕ) (t : ℝ) (r : Block k) :=
  (∑ i ∈ Finset.range (n+1), value r (slope m c (a i))*t^i) +
  (∑ i ∈ Finset.range n, (value r (a (i+1))*((i:ℝ)+1))*t^i)

def Silent (a : ℕ → Code k) (n : ℕ) (I : Set ℝ) (x : ℝ → Block k) :=
  ∀ t ∈ I, series a n t (x t) = 0

theorem chain (u : Runs m S c I x) (w : t ∈ I) (a : ℕ → Code k) (n : ℕ) :
    HasDerivAt (fun s => series a n s (x s)) (rate m c a n t (x t)) t := by
  induction n with
  | zero =>
    simp only [series,rate,zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,
      mul_one,Finset.range_zero,Finset.sum_empty,add_zero]
    exact (slopes m c _).deriv u w
  | succ n ih =>
    have r := (slopes m c (a (n+1))).deriv u w
    simp only [series,Finset.sum_range_succ _ (n+1)]
    convert! ih.fun_add (r.fun_mul ((hasDerivAt_id' t).pow (n+1))) using 1
    simp only [rate,Finset.sum_range_succ _ (n+1),Finset.sum_range_succ _ n,
      Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,Pi.pow_apply]
    ring

theorem silent_rate (u : Runs m S c I x) (o : IsOpen I)
    (b : Silent a n I x) (w : t ∈ I) : rate m c a n t (x t) = 0 := by
  have e : (fun _ => (0:ℝ)) =ᶠ[𝓝 t] fun s => series a n s (x s) := by
    filter_upwards [o.mem_nhds w] with s j using (b s j).symm
  exact ((chain u w a n).congr_of_eventuallyEq e).unique (hasDerivAt_const _ _)

end
end Three.FastZone
