module

public import ThreeBody.RayMirror

/-! # Matching two collinear falls by the fraction along the base -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

/-- If the second focus is no farther to the right, every fraction reached
by Q also occurs during P, strictly after P started moving. -/
structure Match (M : Masses) (h T S : ℝ) (P Q : Track) where
  first : Focus M h T P
  second : Focus M h S Q
  apart : Separate P Q T S
  right : 0 < W M (P.x 0)
  initial : P.x 0 < Q.x 0
  sync : ℝ → ℝ
  domain : ∀ t ∈ Icc 0 S, sync t ∈ Icc 0 T
  same : ∀ t ∈ Icc 0 S, P.x (sync t) = Q.x t

theorem match_exists (H : Focus M h T P) (G : Focus M h S Q) (hd : Separate P Q T S)
    (ha : 0 < W M (P.x 0)) (hx : P.x 0 < Q.x 0) (he : Q.x S ≤ P.x T) :
    Nonempty (Match M h T S P Q) := by
  have hw := ha.trans ((W_increasing M) (H.inside _ H.start) (G.inside _ G.start) hx)
  have hh (t) (ht : t ∈ Icc 0 S) : ∃ u ∈ Icc 0 T, P.x u = Q.x t := by
    apply intermediate_value_Icc H.time.le H.xc
    have hm := (G.rising hw).monotoneOn
    exact ⟨hx.le.trans (hm G.start ht ht.1),(hm ht G.finish ht.2).trans he⟩
  choose! f hf hq using hh
  exact ⟨H,G,hd,ha,hx,f,hf,hq⟩

namespace Match
variable (D : Match M h T S P Q)

include D in
lemma other : 0 < W M (Q.x 0) := D.right.trans ((W_increasing M)
  (D.first.inside _ D.first.start) (D.second.inside _ D.second.start) D.initial)

lemma monotone : StrictMonoOn D.sync (Icc 0 S) := by
  intro u hu v hv h
  have he := D.second.rising D.other hu hv h
  rw [← D.same u hu,← D.same v hv] at he
  exact (D.first.rising D.right).lt_iff_lt (D.domain u hu) (D.domain v hv) |>.mp he

lemma after (ht : t ∈ Icc 0 S) : 0 < D.sync t := by
  have he := D.initial.trans_le ((D.second.rising D.other).monotoneOn D.second.start ht ht.1)
  rw [← D.same _ ht] at he
  exact ((D.first.rising D.right).lt_iff_lt D.first.start (D.domain _ ht)).mp he

lemma before (ht : t ∈ Ico 0 S) : D.sync t ∈ Ico 0 T :=
  ⟨(D.after (Ico_subset_Icc_self ht)).le,
    (D.monotone (Ico_subset_Icc_self ht) D.second.finish ht.2).trans_le
      (D.domain _ D.second.finish).2⟩

lemma speed (ht : t ∈ Icc 0 S) : 0 < P.p (D.sync t) :=
  D.first.p_positive D.right ⟨D.after ht,(D.domain _ ht).2⟩

lemma continuous : ContinuousOn D.sync (Icc 0 S) := by
  have hc := D.first.xc.domRestrict.isClosedEmbedding
    (fun a b he => Subtype.ext ((D.first.rising D.right).injOn a.property b.property he))
  let f : Icc 0 S → Icc 0 T := fun u => ⟨_,D.domain u.val u.property⟩
  have hf : Continuous f := by
    apply hc.toIsEmbedding.continuous_iff.mpr
    exact D.second.xc.domRestrict.congr fun u => (D.same _ u.property).symm
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hf)

lemma derivative (ht : t ∈ Ioo 0 S) :
    HasDerivAt D.sync (Q.rate t * Q.p t / (P.rate (D.sync t)*P.p (D.sync t))) t := by
  have hu := Ioo_subset_Icc_self ht
  have hr := D.domain t hu
  apply HasDerivAt.of_comp_left (D.continuous.continuousAt (Icc_mem_nhds ht.1 ht.2))
    (D.first.dx _ hr) (D.second.dx t hu)
    (mul_pos (D.first.tick _ hr) (D.speed hu)).ne'
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hw
  exact D.same u hw

end Match

end ThreeBody.Release.Cut
