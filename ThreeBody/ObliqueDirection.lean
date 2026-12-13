module

public import ThreeBody.ObliqueTrack
public import ThreeBody.NoReturn
public import ThreeBody.Crossing

/-! # The positive-cosine branch stays on its side and misses the binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Law
variable (N : Law P s)
include N

lemma start : 0 ∈ Ico 0 P.T := left_mem_Ico.mpr N.time
lemma last : P.T ∈ Icc 0 P.T := right_mem_Icc.mpr N.time.le

lemma on_circle (ht : t ∈ Ico 0 P.T) : |P.C t| ≤ 1 ∧ |P.S t| ≤ 1 := by
  have hh := N.circle _ ht
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [hh,sq_nonneg (P.S t),sq_nonneg (P.C t)]

lemma H_strict (ht : t ∈ Ioc 0 P.T)
    (hg : ∀ u ∈ Ioo 0 t, 0 < P.g u) (he : t < P.T) : 0 < P.H t := by
  have hz : Icc 0 t ⊆ Ico 0 P.T := fun _ h => ⟨h.1,h.2.trans_lt he⟩
  obtain ⟨u,hu,hv⟩ := exists_hasDerivAt_eq_slope P.H
    (fun x => P.ε^3 * P.g x * P.a x^2 * P.S x) ht.1 (N.Hc.mono hz)
    (fun x h => N.dH x ⟨h.1,h.2.trans he⟩)
  rw [N.zero,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at hv
  rw [← hv]
  have hi := hz (Ioo_subset_Icc_self hu)
  have := N.small
  have := N.gap _ hi
  have := N.sine _ hi
  have := hg _ hu
  have := ht.1
  positivity

end Law

structure Near (P : Track) (s lam K Tmax c : ℝ) : Prop extends Law P s, Control P K where
  strength : 0 < s
  grav : 0 < lam
  bound : 0 < K
  cap : P.T ≤ Tmax
  angle : 0 < c
  lead : c/2 < P.C 0
  close : Close P lam (lam*c)

namespace Near
variable (N : Near P s lam K Tmax c)
include N

lemma drive_pos (ht : t ∈ Ioo 0 P.T) (hc : c/2 < P.C t) : 0 < P.g t := by
  have hh := (abs_le.mp (N.close _ ht)).1
  linarith only [hh,mul_lt_mul_of_pos_left hc N.grav,mul_pos N.grav N.angle]

lemma cos_floor (ht : t ∈ Ico 0 P.T) : c/2 < P.C t := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he]; exact N.lead
  by_contra! hh
  have hz : Icc 0 t ⊆ Ico 0 P.T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  obtain ⟨z,hz',_,hb,hd⟩ := first_upcrossing (f := fun u => c/2 - P.C u) hp
    (sub_neg.mpr N.lead) (sub_nonneg.mpr hh) (continuousOn_const.sub (N.Cc.mono hz))
  have hT := hz'.2.trans_lt ht.2
  have hi : z ∈ Ioo 0 P.T := ⟨hz'.1,hT⟩
  have hh' : 0 < P.H z := by
    apply N.H_strict ⟨hz'.1,hT.le⟩ _ hT
    intro u hu
    exact N.drive_pos ⟨hu.1,hu.2.trans hT⟩ (sub_neg.mp (hb _ (Ioo_subset_Ico_self hu)))
  have hneg := hd _ ((N.dC z hi).const_sub (c/2))
  have := N.sine _ (Ioo_subset_Ico_self hi)
  have := N.gap _ (Ioo_subset_Ico_self hi)
  have := (N.recoil _ hi).1
  exact (by positivity : 0 < P.H z * P.S z * (1 / P.a z ^ 2 + P.j z)).not_ge
    (neg_nonneg.mp hneg)

lemma H_inc : StrictMonoOn P.H (Ico 0 P.T) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) N.Hc
  rw [interior_Ico]
  intro t ht
  rw [(N.dH t ht).deriv]
  have hz := Ioo_subset_Ico_self ht
  have := N.sine _ hz
  have := N.gap _ hz
  have := N.drive_pos ht (N.cos_floor hz)
  have := N.small
  positivity

lemma positive : 0 < P.a P.T := by
  obtain ⟨z,hz,hz'⟩ := exists_between N.time
  have hi : z ∈ Ico 0 P.T := ⟨hz.le,hz'⟩
  have hp := N.H_inc N.start hi hz
  rw [N.zero] at hp
  have ha : P.H z ^ 2 ≤ K * P.a P.T := by
    apply ge_of_tendsto ((end_tendsto N.time N.ac).const_mul K)
    filter_upwards [Ioo_mem_nhdsLT hz'] with u hu
    have hh : u ∈ Ioo 0 P.T := ⟨hz.trans hu.1,hu.2⟩
    exact (pow_le_pow_left₀ hp.le (N.H_inc hi (Ioo_subset_Ico_self hh) hu.1).le 2).trans
      (N.spin _ hh)
  exact pos_of_mul_pos_right ((sq_pos_of_pos hp).trans_le ha) N.bound.le

lemma ordinary :
    ContinuousOn P.u (Icc 0 P.T) ∧ ContinuousOn P.H (Icc 0 P.T) ∧
    ContinuousOn P.C (Icc 0 P.T) ∧ ContinuousOn P.S (Icc 0 P.T) ∧ P.S P.T = 0 :=
  N.finish N.positive

lemma circle_end : P.C P.T ^ 2 + P.S P.T ^ 2 = 1 := by
  obtain ⟨_,_,hc,hs,_⟩ := N.ordinary
  exact end_eq N.time ((hc.pow 2).add (hs.pow 2)) continuousOn_const
    (fun _ ht => N.circle _ (Ioo_subset_Ico_self ht))

lemma cosine : P.C P.T = 1 := by
  have hp : c/2 ≤ P.C P.T := by
    apply ge_of_tendsto (end_tendsto N.time N.ordinary.2.2.1)
    filter_upwards [Ioo_mem_nhdsLT N.time] with t ht
    exact (N.cos_floor (Ioo_subset_Ico_self ht)).le
  have he := N.circle_end
  rw [N.ordinary.2.2.2.2] at he
  nlinarith only [he,hp,N.angle]

lemma closed_gap (ht : t ∈ Icc 0 P.T) : 0 < P.a t := by
  rcases ht.2.eq_or_lt with he | he
  · rw [he]; exact N.positive
  exact N.gap _ ⟨ht.1,he⟩

end Near

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track}
variable (A : Family L p s lam K Tmax c d)
include A

lemma near : ∀ᶠ i in L, Near (p i) s lam K Tmax c := by
  filter_upwards [A.tracks,A.close (lam*c) (mul_pos A.grav A.angle.1),
    A.cos_limit.eventually (lt_mem_nhds (half_lt_self A.angle.1))] with i hi hg hs
  exact ⟨hi.1,hi.2.1,A.strength,A.grav,A.bound,hi.2.2,A.angle.1,hs,hg⟩

theorem aligned : ∀ᶠ i in L, 0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1 :=
  A.near.mono fun _ N => ⟨N.positive,N.cosine⟩

end Family
end ThreeBody.Release.Oblique
