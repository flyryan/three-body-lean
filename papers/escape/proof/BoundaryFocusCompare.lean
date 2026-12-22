import BoundaryLiftFinal

/-! As the penalty grows, a fixed feasible comparison beats any fixed surplus. -/
namespace Three.BoundaryFocus
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryLift
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


variable {c z a b : ℝ} {d : ℕ} {t : ℝ → ℝ}

lemma below (h : 0<d) (g : (z-c)^2 < a)
    (e : ∀ L,bias d L c (t L)≤b+bias d L c z) :
    ∀ᶠ L in atTop,(t L-c)^2 < a := by
  have f := pow_lt_pow_left₀ g (sq_nonneg _) h.ne'
  have u : Tendsto (fun L : ℝ=>L^(2*d) * (a^d-((z-c)^2)^d)) atTop atTop :=
    (tendsto_pow_atTop (show 2*d≠0 by positivity)).atTop_mul_const (sub_pos.mpr f)
  filter_upwards [u.eventually (eventually_gt_atTop b)] with L l
  by_contra! r
  have v := pow_le_pow_left₀ ((sq_nonneg _).trans g.le) r d
  have w := mul_le_mul_of_nonneg_left v (show (0:ℝ)≤L^(2*d) by
    rw [mul_comm 2,pow_mul];exact sq_nonneg _)
  have o := e L
  unfold bias at o
  linarith

end
end Three.BoundaryFocus
