module

public import ThreeBody.ObliqueLayerImpulse

/-! # Recover the side of first alignment without evaluating a binary angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- A harmless zero extension. Only the product with the final gap is needed
in the limit, and this product agrees with the ordinary expression. -/
def endpointRadial (P : Track) (s : ℝ) :=
  if 0 < P.a P.T then radial P s P.T else 0

namespace Band
variable (N : Band P s K Tmax)
include N

lemma final_sign (hp : 0 < P.a P.T) : P.C P.T = 1 ∨ P.C P.T = -1 := by
  obtain ⟨_,_,hc,hs,hz⟩ := N.finish hp
  have he : P.C P.T ^ 2 + P.S P.T ^ 2 = 1 :=
    end_eq N.time ((hc.pow 2).add (hs.pow 2)) continuousOn_const
      (fun _ ht => N.circle _ (Ioo_subset_Ico_self ht))
  rw [hz] at he
  have ht : (P.C P.T - 1)*(P.C P.T + 1) = 0 := by linarith only [he]
  simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] using ht

lemma end_cont (hp : 0 < P.a P.T) :
    ContinuousOn (X P s) (Icc 0 P.T) ∧ ContinuousOn (Y P s) (Icc 0 P.T) := by
  obtain ⟨hu,hh,hc,hs,_⟩ := N.finish hp
  have ha : ∀ t ∈ Icc 0 P.T, P.a t ≠ 0 := by
    intro t ht
    rcases ht.2.eq_or_lt with he | he
    · rw [he]; exact hp.ne'
    exact (N.gap _ ⟨ht.1,he⟩).ne'
  have hr : ContinuousOn (radial P s) (Icc 0 P.T) :=
    continuousOn_const.sub ((hh.pow 2).div N.ac ha)
  have hb : ContinuousOn (tangent P) (Icc 0 P.T) := hh.mul hu
  exact ⟨(hc.mul hr).sub (hs.mul hb),(hs.mul hr).add (hc.mul hb)⟩

lemma endpoint_bound :
    |endpointRadial P s| ≤ P.ε^3 * margin s K Tmax * Tmax + |s * P.C 0| := by
  unfold endpointRadial
  split
  next hp =>
    have he : |X P s P.T| ≤ P.ε^3 * margin s K Tmax * Tmax + |s * P.C 0| := by
      apply le_of_tendsto (end_tendsto N.time (N.end_cont hp).1.abs)
      filter_upwards [Ioo_mem_nhdsLT N.time] with x hx
      have hh := (abs_add_le _ _).trans
        (add_le_add (N.X_small (Ioo_subset_Ico_self hx)) (le_refl |s * P.C 0|))
      rw [sub_add_cancel] at hh
      exact hh
    rcases N.final_sign hp with hc | hc <;>
      simpa only [X,hc,(N.finish hp).2.2.2.2,zero_mul,sub_zero,one_mul,neg_one_mul,abs_neg] using he
  next =>
    have := N.strength
    have := N.bound
    have := N.small
    have := N.time.trans_le N.cap
    rw [abs_zero]
    unfold margin
    positivity

lemma endpoint_identity :
    endpointSpin P ^ 2 = P.a P.T * (s - endpointRadial P s) := by
  by_cases hp : 0 < P.a P.T
  · simp only [endpointSpin,endpointRadial,ite_eq_left hp,radial,sub_sub_cancel]
    field_simp
  have hz := le_antisymm (le_of_not_gt hp) N.a_end
  rw [endpointSpin,ite_eq_right hp,hz,zero_mul]
  norm_num

end Band
namespace Steady
variable (N : Steady P s K Tmax)
include N

lemma orientation (hh : endpointSpin P ≠ 0) :
    0 < P.a P.T ∧ 0 < P.C P.T * endpointSpin P := by
  have hp : 0 < P.a P.T := by
    by_contra hn
    exact hh (ite_eq_right hn)
  refine ⟨hp,?_⟩
  have hu : 0 ≤ P.u P.T := by
    apply ge_of_tendsto (end_tendsto N.time (N.finish hp).1)
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    exact N.approach (Ioo_subset_Ico_self ht)
  have hy : s/2 ≤ Y P s P.T := by
    apply ge_of_tendsto (end_tendsto N.time (N.end_cont hp).2)
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    exact N.largeY _ (Ioo_subset_Ico_self ht)
  rw [Y,(N.finish hp).2.2.2.2,zero_mul,zero_add,tangent,← mul_assoc] at hy
  rw [endpointSpin,ite_eq_left hp]
  exact pos_of_mul_pos_left ((half_pos N.strength).trans_le hy) hu

end Steady
namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma endpoint_zero : Tendsto (fun i => endpointRadial (p i) s) L (𝓝 0) := by
  have hh := A.lenz_err.add (A.cos_zero.const_mul s).abs
  rw [mul_zero,abs_zero,add_zero] at hh
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
      (A.band.mono fun _ N => N.endpoint_bound))

end Layer

end ThreeBody.Release.Oblique
