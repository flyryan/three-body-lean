module

public import ThreeBody.FlightAllowance
public import ThreeBody.ReleaseWarning

/-! # Physical states and arbitrary ordinary prefixes of a noncollinear motion -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E} {z w₀ : ℝ → State E}

/-- Closed ordinary prefixes, with the equations required at both ends. -/
abbrev Piece (M : Masses) (T : ℝ) (z : ℝ → State E) :=
  FlowPiece (field M) (fun s => triangle s.1) T z

def durations (M : Masses) (Z : State E) :=
  {t : ℝ | 0 < t ∧ ∃ z, z 0 = Z ∧ Piece M t z}

def untilLine (M : Masses) (Z : State E) := sSup (durations M Z)

lemma piece_same (H : Piece M T z) (G : Piece M S w₀)
    (he : z 0 = w₀ 0) (ht : t ∈ Icc 0 T) (hs : t ≤ S) : z t = w₀ t :=
  ((H.prefix ht.2).same (G.prefix hs) (fun _ h => field_smooth M h) he)
    (right_mem_Icc.mpr ht.1)

lemma to_piece (H : Stretch M T q v) (ht : t < T) : Piece M t (phase q v) :=
  fun u hu => let h : u ∈ Ico 0 T := ⟨hu.1,hu.2.trans_lt ht⟩
              ⟨H.rank u h,(H.speed u h).prodMk (H.newton u h)⟩

lemma to_stretch (H : Piece M T z) (ht : 0 < T) :
    Stretch M T (fun u => (z u).1) (fun u => (z u).2) :=
  ⟨ht,fun u hu => (H u (Ico_subset_Icc_self hu)).1,
    fun u hu => (H u (Ico_subset_Icc_self hu)).2.fst,
    fun u hu => (H u (Ico_subset_Icc_self hu)).2.snd⟩

lemma longer_piece {d : ℝ} (H : Piece M T z) (ht : 0 < T)
    (G : Piece M d w₀) (hd : 0 < d) (he : w₀ 0 = z T) :
    T+d ∈ durations M (z 0) := by
  refine ⟨add_pos ht hd,splice z w₀ T,before _ _ ht.le,H.link ?_ he⟩
  rwa [add_sub_cancel_left]

lemma Stretch.duration (H : Stretch M T q v) (ht : t ∈ Ioo 0 T) :
    t ∈ durations M (q 0,v 0) := ⟨ht.1,phase q v,rfl,to_piece H ht.2⟩

theorem Stretch.less (H : Stretch M T q v) (hb : BddAbove (durations M (q 0,v 0))) :
    T ≤ untilLine M (q 0,v 0) := by
  apply le_of_forall_lt
  intro t ht
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt H.time ht)
  exact ((le_max_right _ _).trans_lt hs).trans_le
    (le_csSup hb (H.duration ⟨(le_max_left _ _).trans_lt hs,hs'⟩))

theorem Stretch.same (H : Stretch M T q v) (G : Stretch M S p w)
    (he : phase q v 0 = phase p w 0) (ht : t ∈ Ico 0 T) (hs : t < S) :
    phase q v t = phase p w t :=
  piece_same (to_piece H ht.2) (to_piece G hs) he (right_mem_Icc.mpr ht.1) le_rfl

theorem durations_ne [CompleteSpace E] (M : Masses) (hq : triangle Z.1) :
    (durations M Z).Nonempty := by
  obtain ⟨d,hd,h⟩ := flow_near (field_smooth M (V := Z.2) hq) (phase_near (z := Z) hq)
  exact ⟨d,hd,h.self_of_nhds⟩

theorem durations_longer [CompleteSpace E] (ht : t ∈ durations M Z) :
    ∃ r ∈ durations M Z, t < r := by
  obtain ⟨ha,z,rfl,H⟩ := ht
  have hp := (H t (right_mem_Icc.mpr ha.le)).1
  obtain ⟨d,hd,h⟩ := flow_near (field_smooth M (V := (z t).2) hp) (phase_near (z := z t) hp)
  obtain ⟨w,hw,G⟩ := h.self_of_nhds
  exact ⟨t+d,longer_piece H ha G hd hw,lt_add_of_pos_right _ hd⟩

end ThreeBody.Release
