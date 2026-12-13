module

public import ThreeBody.ObliqueLayerTorque

/-! # Approximation from inside, including a possible binary endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- The stopping point can be chosen arbitrarily close to T. Keeping extra
powers here preserves the smaller time and spin terms in later estimates. -/
structure Before (P : Track) (t : ℝ) : Prop where
  inside : t ∈ Ioo 0 P.T
  time : |t - P.T| ≤ P.ε^12
  spin : |endpointSpin P - P.H t| ≤ P.ε^12
  last : P.S t ≤ P.ε^12 ∨ P.a t ≤ P.ε^12

namespace Band
variable (N : Band P s K Tmax)
include N

lemma spin_end : Tendsto P.H (𝓝[<] P.T) (𝓝 (endpointSpin P)) := by
  unfold endpointSpin
  split
  next hp => exact end_tendsto N.time (N.finish hp).2.1
  next hp =>
    have ha := le_antisymm (le_of_not_gt hp) N.a_end
    have hu := ((end_tendsto N.time N.ac).const_mul K).sqrt
    rw [ha,mul_zero,Real.sqrt_zero] at hu
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    apply Real.le_sqrt_of_sq_le
    rw [Function.comp_apply,sq_abs]
    exact N.spin _ ht

lemma before : ∃ t ∈ Ioo 0 P.T, Before P t := by
  have hp := pow_pos N.small 12
  have hm : ∀ᶠ t in 𝓝[<] P.T, P.S t ≤ P.ε^12 ∨ P.a t ≤ P.ε^12 := by
    by_cases hd : 0 < P.a P.T
    · have hh := end_tendsto N.time (N.finish hd).2.2.2.1
      rw [(N.finish hd).2.2.2.2] at hh
      exact (hh.eventually (gt_mem_nhds hp)).mono fun _ h => Or.inl (le_of_lt h)
    exact ((end_tendsto N.time N.ac).eventually (gt_mem_nhds
      ((le_of_not_gt hd).trans_lt hp))).mono fun _ h => Or.inr (le_of_lt h)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] P.T) (𝓝 P.T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[<] P.T, t ∈ Ioo 0 P.T := Ioo_mem_nhdsLT N.time
  obtain ⟨z,hz,hu,hs,hw⟩ := (hi.and ((Metric.tendsto_nhds.mp ht _ hp).and
      ((Metric.tendsto_nhds.mp N.spin_end _ hp).and hm))).exists
  rw [Real.dist_eq] at hu
  rw [Real.dist_eq,abs_sub_comm] at hs
  exact ⟨z,hz,hz,hu.le,hs.le,hw⟩

lemma discrepancy_sample (lam M v : ℝ) (ht : t ∈ Ioo 0 P.T) :
    ∃ z ∈ Ioo 0 P.T, discrepancy P s lam M v t = discrepancyRate P s lam M v z * t := by
  have hz : discrepancy P s lam M v 0 = 0 := by
    simp [discrepancy,N.zero,N.rest,Power.Kernel.clock_zero]
  have hc : ContinuousOn (discrepancy P s lam M v) (Ico 0 P.T) :=
    (N.Hc.div_const _).sub
      ((continuousOn_const.mul ((Power.second.clock_cont N.strength).comp_continuousOn N.uc)).add
       (continuousOn_const.mul ((Power.third.clock_cont N.strength).comp_continuousOn N.uc)))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 P.T) :
      HasDerivAt (discrepancy P s lam M v) (discrepancyRate P s lam M v x) x := by
    have := N.small
    convert! ((N.dH x hx).div_const (P.ε^4)).sub
      (((N.along Power.second hx).const_mul (3*lam*v)).add
        ((N.along Power.third hx).const_mul (3*lam*M/2))) using 1
    unfold discrepancyRate drive
    field_simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope
    (discrepancy P s lam M v) (discrepancyRate P s lam M v) ht.1
    (hc.mono (fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩))
    (fun _ h => hd _ (Ioo_subset_Ioo_right ht.2.le h))
  rw [hz,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
  exact ⟨x,Ioo_subset_Ioo_right ht.2.le hx,he.symm⟩

end Band
namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma select_before : ∃ x : ι → ℝ, ∀ᶠ i in L, Before (p i) (x i) := by
  obtain ⟨x,_,he⟩ := select_points (A.band.mono fun _ N => N.before)
  exact ⟨x,he⟩

lemma discrepancy_zero (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => discrepancy (p i) s lam M v (x i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, discrepancy (p i) s lam M v (x i) =
      discrepancyRate (p i) s lam M v t * x i := by
    filter_upwards [A.band,hx] with i N ht
    exact N.discrepancy_sample _ _ _ ht
  obtain ⟨w,hw,he⟩ := select_points hh
  have hu := (A.derivative_match hw).zero_mul_isBoundedUnder_le (g := x) (by
    refine ⟨Tmax,?_⟩
    change ∀ᶠ i in L, ‖x i‖ ≤ Tmax
    filter_upwards [A.band,hx] with i N ht
    rw [Real.norm_eq_abs,abs_of_pos ht.1]
    exact ht.2.le.trans N.cap)
  exact hu.congr' (he.mono fun _ h => h.symm)

end Layer

end ThreeBody.Release.Oblique
