module

public import ThreeBody.TravelLimit
public import ThreeBody.FiniteVelocity

/-! # Every finite maximal noncollinear stretch with zero angular momentum ends at a lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E}

lemma Arrival.agree (H : Arrival M T q v) (G : Arrival M S p w)
    (he : phase q v 0 = phase p w 0) (ht : T ≤ S) : EqOn q p (Icc 0 T) := by
  have hd : EqOn q p (Ico 0 T) :=
    fun _ hu => congrArg Prod.fst (H.same G.toStretch he hu (hu.2.trans_le ht))
  exact hd.of_subset_closure H.continuous (G.continuous.mono (Icc_subset_Icc le_rfl ht))
    Ico_subset_Icc_self (by rw [closure_Ico H.time.ne])

theorem Alignment.latest (H : Alignment M T q v) (G : Stretch M S p w)
    (he : phase q v 0 = phase p w 0) : S ≤ T := by
  by_contra! h
  have hg : Arrival M T p w := by
    have hi : Icc 0 T ⊆ Ico 0 S := fun _ hu => ⟨hu.1,hu.2.trans_lt h⟩
    exact ⟨to_stretch (to_piece G h) H.time,
      fun u hu => (G.speed u (hi hu)).continuousAt.continuousWithinAt⟩
  have ht := H.agree hg he le_rfl (right_mem_Icc.mpr H.time.le)
  exact (line_iff _).mp H.line (by rw [ht]; exact G.rank T ⟨H.time.le,h⟩)

theorem Alignment.unique (H : Alignment M T q v) (G : Alignment M S p w)
    (he : phase q v 0 = phase p w 0) :
    T = S ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Ico 0 T) := by
  have ht := le_antisymm (G.latest H.toStretch he.symm) (H.latest G.toStretch he)
  exact ⟨ht,H.agree G.toArrival he ht.le,
    fun _ hu => congrArg Prod.snd (H.same G.toStretch he hu (hu.2.trans_le ht.le))⟩

theorem Alignment.bounded (H : Alignment M T q v) : BddAbove (durations M (q 0,v 0)) := by
  refine ⟨T,?_⟩
  rintro s ⟨hs,z,hz,G⟩
  exact H.latest (to_stretch G hs) hz.symm

theorem Alignment.end_time (H : Alignment M T q v) : T = untilLine M (q 0,v 0) := by
  refine le_antisymm (H.less H.bounded) (csSup_le
    ⟨T/2,H.duration ⟨half_pos H.time,half_lt_self H.time⟩⟩ ?_)
  rintro s ⟨hs,z,hz,G⟩
  exact H.latest (to_stretch G hs) hz.symm

variable [CompleteSpace E]

theorem Arrival.longer (H : Arrival M T q v) (hq : triangle (q T)) :
    ∃ r ∈ durations M (q 0,v 0), T < r := by
  obtain ⟨V,hV⟩ := bounded_velocity_limit H.time H.continuous H.newton
    (Sundman.ordinary_triangle M hq)
  obtain ⟨d,hd,h⟩ := flow_near (field_smooth M (V := V) hq) (phase_near (z := (q T,V)) hq)
  have hw := ((end_tendsto H.time H.continuous).prodMk_nhds hV).eventually h
  have hi : T-d < T := sub_lt_self T hd
  obtain ⟨u,hu,hs,z,hz,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT H.time)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hi)).and hw)).exists
  exact ⟨u+d,longer_piece (to_piece H.toStretch hu.2) hu.1 he hd hz,sub_lt_iff_lt_add.mp hs.1⟩

theorem first_alignment (M : Masses) (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2)
    (hb : BddAbove (durations M Z)) :
    ∃ q v, phase q v 0 = Z ∧ Alignment M (untilLine M Z) q v := by
  obtain ⟨z,G⟩ := join_all M hq
  have H := G.stretch hb (durations_ne M hq)
  obtain ⟨p,hp,K⟩ := H.close (by rw [G.1];exact hn)
  have he : (p 0,(z 0).2) = Z := by rw [hp H.start];exact G.1
  refine ⟨p,fun u => (z u).2,he,K,(line_iff _).mpr ?_⟩
  intro hr
  obtain ⟨r,hr',ht⟩ := K.longer hr
  rw [he] at hr'
  exact ht.not_ge (le_csSup hb hr')

end ThreeBody.Release
