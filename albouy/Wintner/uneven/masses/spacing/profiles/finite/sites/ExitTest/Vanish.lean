module

public import ExitTest.Control

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology
namespace ListOfTests

/-- A strict simultaneous improvement on every late tail forces all the
functions to vanish on one and the same tail. -/
lemma zero {L : ListOfTests}
    (h : ∀ i ≤ L.last, L.Small (L.member i))
    (l : ∀ i ≤ L.last, Tendsto (L.member i) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, ∀ i ≤ L.last, L.member i t=0 := by
  have a : ∀ᶠ t in atTop, ∀ i ≤ L.last, |L.member i t|≤1 ∧
      ∀ C ≥ 0, L.Bound t C → |L.member i t| ≤ 1/2*C / √t := by
    have u : ∀ᶠ t in atTop, ∀ i : Fin (L.last+1), |L.member i t|≤1 ∧
        ∀ C ≥ 0, L.Bound t C → |L.member i t| ≤ 1/2*C / √t := by
      apply eventually_all.mpr
      intro i
      have e:=Nat.le_of_lt_succ i.isLt
      filter_upwards [(l i e).eventually (Metric.ball_mem_nhds 0 one_pos),
        h i e _ (by norm_num : (0:ℝ)<1/2)] with t r k
      rw [Real.dist_eq,sub_zero] at r
      exact ⟨r.le,k⟩
    exact u.mono fun t f i e => f ⟨i,Nat.lt_succ_of_le e⟩
  obtain ⟨b,v⟩:=eventually_atTop.mp (a.and (eventually_ge_atTop 1))
  have m (n : ℕ) : L.Bound b ((1/2)^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact fun i h t s => ((v t s).1 i h).1
    | succ n ih =>
      intro i e t z
      rw [pow_succ']
      refine (((v t z).1 i e).2 ((1/2)^n) (by positivity) (ih.later z)).trans
        (div_le_self (by positivity) ?_)
      exact Real.one_le_sqrt.mpr (v t z).2
  filter_upwards [eventually_ge_atTop b] with t s i e
  exact abs_nonpos_iff.mp (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
    (fun n => m n i e t s))

end ListOfTests

end ExitTest
