module

public import ThreeBody.ObliqueContraction

/-! # Uniqueness of a sufficiently remote binary release under the matched scalar laws -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

/-- A simple conservative threshold. The direct cubic test in Pair.rigid
works up to ε³ cost < 2 λ with ε³ ≤ 1. -/
def cutoff (s lam K : ℝ) := min 1 (2*lam / cost s lam K)

lemma cutoff_pos (hs : 0 < s) (hl : 0 < lam) (hk : 0 < K) : 0 < cutoff s lam K :=
  lt_min zero_lt_one (div_pos (mul_pos two_pos hl) (cost_pos hs hl hk))

theorem Pair.of_cutoff (N : Pair P Q a T ε s lam K) (hs : 0 < s) (hl : 0 < lam)
    (he : ε < cutoff s lam K) : Identical P Q T := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have hp := N.small
  have hv : ε^3 ≤ ε := by
    rw [show ε^3 = ε*ε^2 by ring]
    exact mul_le_of_le_one_right hp.le (pow_le_one₀ hp.le h₁.le)
  exact N.rigid hs hl (hv.trans h₁.le)
    ((lt_div_iff₀ (cost_pos hs hl N.kpos)).mp (hv.trans_lt h₂))

theorem uniqueness {s lam K : ℝ} (hs : 0 < s) (hl : 0 < lam) (hk : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {P Q : Branch} {a : ℝ → ℝ} {T ε : ℝ}, ε < ε₀ →
      Pair P Q a T ε s lam K → Identical P Q T :=
  ⟨cutoff s lam K,cutoff_pos hs hl hk,fun he N => N.of_cutoff hs hl he⟩

/-- Once the two gap clocks have been matched, agreement of their speeds
forces exactly the same physical time, including the collision time. -/
theorem Pair.same_clock (N : Pair P Q a T ε s lam K) (h : Identical P Q T)
    {σ : ℝ → ℝ} (hc : ContinuousOn σ (Icc 0 T)) (hz : σ 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt σ (P.u t / Q.u t) t)
    (ht : t ∈ Icc 0 T) : σ t = t := by
  rcases ht.1.eq_or_lt with he | hp
  · rwa [← he]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope σ (fun z => P.u z / Q.u z) hp
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun z ha => hd z (Ioo_subset_Ioo_right ht.2 ha))
  have hi := Ioo_subset_Ioo_right ht.2 hx
  rw [(h.agree x hi).2.2.2.2,div_self (N.right.speed _ hi).ne',
    hz,sub_zero,sub_zero,eq_div_iff hp.ne',one_mul] at he
  exact he.symm

end Binary

end ThreeBody.Release.Oblique
