module

public import ThreeBody.ObliqueAllImpulse

/-! # Endpoint values with the same error bounds even at a binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- Values used to state one nonsingular algebraic identity. The binary
conventions make no assertion about a terminal velocity or a terminal angle. -/
def endX (P : Track) (s : ℝ) :=
  if 0 < P.a P.T then X P s P.T else s * P.C 0
def endY (P : Track) (s : ℝ) :=
  if 0 < P.a P.T then reducedY P s P.T else s
def endD (P : Track) (s : ℝ) :=
  if 0 < P.a P.T then drift P s P.T else 0

def divisor (P : Track) (s : ℝ) := endY P s ^ 2 + lastH P ^ 2 * (2*s - endD P s)
def multiplier (P : Track) (s : ℝ) := (s + side P * endX P s) / divisor P s

def signed (P : Track) := side P * √(P.a P.T) / P.ε^3

namespace Stable
variable (N : Stable P s K Tmax)
include N

lemma X_control : |endX P s - s * P.C 0| ≤ P.ε^3 * (margin s K Tmax * Tmax) := by
  have hs := N.strength
  have := N.small
  have := N.time.trans_le N.cap
  have := N.bound
  unfold endX
  split
  next hp =>
    apply le_of_tendsto (((end_tendsto N.time (N.end_cont hp).1).sub_const (s*P.C 0)).abs)
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    exact (N.X_small (Ioo_subset_Ico_self ht)).trans_eq (by ring)
  next =>
    rw [sub_self,abs_zero]
    unfold margin
    positivity

lemma Y_control : |endY P s - s| ≤ P.ε^3 * sineCap s K Tmax := by
  have := N.small
  have := N.strength
  have := N.time.trans_le N.cap
  have := N.bound
  unfold endY
  split
  next hp =>
    have hh : Tendsto (reducedY P s) (𝓝[<] P.T) (𝓝 (reducedY P s P.T)) :=
      (end_tendsto N.time (N.end_cont hp).2).div_const _
    apply le_of_tendsto (hh.sub_const s).abs
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    exact N.reducedY_small (Ioo_subset_Ico_self ht) N.short
  next =>
    rw [sub_self,abs_zero]
    unfold sineCap spinCap
    positivity

lemma D_control : |endD P s| ≤ P.ε^3 * (4*K^2*Tmax) := by
  have := N.small
  have := N.time.trans_le N.cap
  unfold endD
  split
  next hp =>
    obtain ⟨hu,hh,_⟩ := N.finish hp
    have ha : ∀ t ∈ Icc 0 P.T, P.a t ≠ 0 := by
      intro t ht
      rcases ht.2.eq_or_lt with he | he
      · rw [he]; exact hp.ne'
      exact (N.gap _ ⟨ht.1,he⟩).ne'
    have hv : ContinuousOn (drift P s) (Icc 0 P.T) :=
      ((hu.pow 2).add ((hh.pow 2).div (N.ac.pow 2)
        (fun t h => pow_ne_zero 2 (ha t h)))).sub
          (continuousOn_const.mul ((continuousOn_const.div N.ac ha).sub continuousOn_const))
    apply le_of_tendsto (end_tendsto N.time hv).abs
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    exact (N.drift_small (Ioo_subset_Ico_self ht)).trans_eq (by ring)
  next =>
    rw [abs_zero]
    positivity

lemma H_control : |lastH P| ≤ P.ε^3 * spinCap K Tmax := by
  apply le_of_tendsto (N.spin_end.div_const (P.S 0)).abs
  filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
  exact N.reducedH_small (Ioo_subset_Ico_self ht)

lemma side_bound : |side P| ≤ 1 := by
  unfold side
  split
  next hp => rcases N.final_sign hp with he | he <;> simp [he]
  next => simp

lemma side_orientation : 0 ≤ side P * lastH P := by
  unfold side
  split
  next hp =>
    have hh : Tendsto (reducedY P s) (𝓝[<] P.T) (𝓝 (reducedY P s P.T)) :=
      (end_tendsto N.time (N.end_cont hp).2).div_const _
    have hy : s/2 ≤ reducedY P s P.T := by
      apply ge_of_tendsto hh
      filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
      exact N.largeY _ (Ioo_subset_Ico_self ht)
    have hu : 0 ≤ P.u P.T := by
      apply ge_of_tendsto (end_tendsto N.time (N.finish hp).1)
      filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
      exact N.approach (Ioo_subset_Ico_self ht)
    rw [normal_Y,sineRatio,(N.finish hp).2.2.2.2,zero_div,zero_mul,zero_add,
      ← mul_assoc] at hy
    rw [lastH,endpointSpin,ite_eq_left hp]
    exact (pos_of_mul_pos_left ((half_pos N.strength).trans_le hy) hu).le
  next => simp

end Stable

end ThreeBody.Release.Oblique
