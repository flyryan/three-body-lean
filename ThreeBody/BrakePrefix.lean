module

public import ThreeBody.BrakeBound
public import ThreeBody.FiniteEnd

/-! # The longest noncollinear interval from a given release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

def spans (M : Masses) (Q : Bodies E) :=
  {s : ℝ | ∃ p w, p 0 = Q ∧ Drop M s p w}

def horizon (M : Masses) (Q : Bodies E) := sSup (spans M Q)

lemma Drop.truncate (H : Drop M T q v) (ht : t ∈ Ioc 0 T) : Drop M t q v :=
  ⟨ht.1,H.rest,fun u hu => H.rank u ⟨hu.1,hu.2.trans ht.2⟩,
    fun u hu => H.speed u ⟨hu.1,hu.2.trans ht.2⟩,
    fun u hu => H.newton u ⟨hu.1,hu.2.trans ht.2⟩⟩

theorem Drop.agree (H : Drop M T q v) (G : Drop M S p w) (he : q 0 = p 0)
    (ht : t ∈ Icc 0 T) (hs : t ≤ S) : phase q v t = phase p w t := by
  have hm := lt_min H.time G.time
  obtain ⟨ha,hb⟩ := (H.truncate (show min T S ∈ Ioc 0 T from ⟨hm,min_le_left _ _⟩)).unique
    (G.truncate ⟨hm,min_le_right _ _⟩) he
  have hh : t ∈ Icc 0 (min T S) := ⟨ht.1,le_min ht.2 hs⟩
  exact Prod.ext (ha hh) (hb hh)

theorem Drop.bounded (H : Drop M T q v) : BddAbove (spans M (q 0)) := by
  let A₀ := A M (q T) (v T)
  refine ⟨max T (T-A₀⁻¹),?_⟩
  rintro S ⟨p,w,he,G⟩
  rcases le_total S T with h|h
  · exact h.trans (le_max_left _ _)
  have hh := H.agree G he.symm (right_mem_Icc.mpr H.time.le) h
  have h₁ : q T = p T := congrArg Prod.fst hh
  have h₂ : v T = w T := congrArg Prod.snd hh
  apply le_trans _ (le_max_right _ _)
  unfold A₀
  rw [h₁,h₂]
  exact (G.deadline ⟨H.time,h⟩).le

lemma Drop.le_horizon (H : Drop M T q v) : T ≤ horizon M (q 0) :=
  le_csSup H.bounded ⟨q,v,rfl,H⟩

structure OpenDrop (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  rank : ∀ u ∈ Ico 0 T, triangle (q u)
  speed : ∀ u ∈ Ico 0 T, HasDerivAt q (v u) u
  newton : ∀ u ∈ Ico 0 T, HasDerivAt v (M.accel (q u)) u

lemma OpenDrop.truncate (H : OpenDrop M T q v) (ht : t ∈ Ioo 0 T) : Drop M t q v :=
  ⟨ht.1,H.rest,fun u hu => H.rank u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => H.speed u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => H.newton u ⟨hu.1,hu.2.trans_lt ht.2⟩⟩

theorem Drop.full (H : Drop M T q v) :
    ∃ p w, p 0 = q 0 ∧ OpenDrop M (horizon M (q 0)) p w := by
  let L := horizon M (q 0)
  have hL := H.time.trans_le H.le_horizon
  have h (s : ℝ) (hs : s ∈ Ioo 0 L) : ∃ d p w, s < d ∧ p 0 = q 0 ∧ Drop M d p w := by
    obtain ⟨d,⟨p,w,hp,G⟩,hd⟩ := exists_lt_of_lt_csSup
      (show (spans M (q 0)).Nonempty from ⟨T,q,v,rfl,H⟩) hs.2
    exact ⟨d,p,w,hd,hp,G⟩
  choose d p w hh using h
  let z := fun u : ℝ => if hu : u ∈ Ioo 0 L then phase (p u hu) (w u hu) u else phase q v u
  have ha (u : ℝ) (hu : u ∈ Ioo 0 L) : z u = phase (p u hu) (w u hu) u := dite_eq_left hu
  have h₀ : z 0 = (q 0,v 0) := dite_eq_right (notMem_Ioo_of_le le_rfl)
  have h₁ (u : ℝ) (hu : u ∈ Ico 0 L) :
      0 < area (z u) ∧ HasDerivAt z (field M (z u)) u := by
    rcases hu.1.eq_or_lt with e|e
    · subst u
      rw [h₀]
      have hT := left_mem_Icc.mpr H.time.le
      refine ⟨H.rank _ hT,?_⟩
      apply (H.own.motion _ hT).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds H.time] with s hs
      by_cases hw : s ∈ Ioo 0 L
      · obtain ⟨hd,hp,G⟩ := hh s hw
        exact (ha s hw).trans (G.agree H hp ⟨hw.1.le,hd.le⟩ hs.le)
      exact dite_eq_right hw
    have hm : u ∈ Ioo 0 L := ⟨e,hu.2⟩
    obtain ⟨hd,hp,G⟩ := hh u hm
    rw [ha u hm]
    have ht : u ∈ Icc 0 (d u hm) := ⟨e.le,hd.le⟩
    refine ⟨G.rank u ht,?_⟩
    apply (G.own.motion _ ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds e hu.2,gt_mem_nhds hd] with s hs hsd
    obtain ⟨hd',hp',G'⟩ := hh s hs
    exact (ha s hs).trans (G'.agree G (hp'.trans hp.symm) ⟨hs.1.le,hd'.le⟩ hsd.le)
  exact ⟨fun u => (z u).1,fun u => (z u).2,congrArg Prod.fst h₀,hL,
    (congrArg Prod.snd h₀).trans H.rest,fun u hu => (h₁ u hu).1,
    fun u hu => (h₁ u hu).2.fst,fun u hu => (h₁ u hu).2.snd⟩

end ThreeBody.Release
