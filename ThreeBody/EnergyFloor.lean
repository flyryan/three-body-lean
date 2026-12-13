module

public import ThreeBody.DirectEnergy

/-! # Attainment and continuity of the least direct-collapse energy

The possible times form an open, unbounded interval. Compactness is
obtained only after restricting to a strictly negative sublevel. The
bounds are uniform for triangles with inertia bounded below, which also
controls changes in the minimum as the triangle varies.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Placement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (M : Masses)

/-- A single compact interval suffices for all the indicated triangles.
Its endpoints are strictly outside the sublevel. -/
theorem window (x : Placement E) {e i : ℝ} (he : e < 0) (hi : 0 < i) :
    ∃ l > (0:ℝ), ∃ r : ℝ, ∀ y : Placement E, i ≤ M.spread y.val →
      ∀ t > 0, energy M y t ≤ e → t ∈ Ioo l r := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨R,A⟩ := schedule_exists F.frame ((F.triangle_iff _).mpr x.property)
  have G := A.valid _ one_pos
  let W := (R 1).valueAt F.frame 1
  have ha := neg_pos.mpr he
  refine ⟨Window.early W (-e) i,Window.positive G.positive_cost ha hi,Window.late W (-e),
    fun y hy t ht hg => ?_⟩
  obtain ⟨S,B⟩ := schedule_exists F.frame ((F.triangle_iff _).mpr y.property)
  rw [M.spread_eq h] at hy
  rw [agrees M y h B ht] at hg
  exact (B.valid _ ht).negative_window G ha hi (hy.trans_eq (B.size ht).symm)
    (by rw [neg_neg]; exact hg)

theorem minimum_exists (x : Placement E) :
    ∃ T > 0, energy M x T < 0 ∧ ∀ t > 0, energy M x T ≤ energy M x t := by
  obtain ⟨s,hs,_,hne⟩ := slow M x (show (-1:ℝ) < 0 by norm_num) one_pos
  have hsp := one_pos.trans hs
  obtain ⟨l,hl,r,H⟩ := window M x hne (size_pos M x)
  have hw := H x le_rfl
  have hs' := hw s hsp le_rfl
  obtain ⟨T,hT,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc l r).Nonempty from ⟨s,Ioo_subset_Icc_self hs'⟩)
    ((cont M x).mono (fun _ h => hl.trans_le h.1))
  have hle : energy M x T ≤ energy M x s := hmin (Ioo_subset_Icc_self hs')
  refine ⟨T,hl.trans_le hT.1,hle.trans_lt hne,fun t ht => ?_⟩
  rcases le_total (energy M x s) (energy M x t) with h|h
  · exact hle.trans h
  exact hmin (Ioo_subset_Icc_self (hw t ht h))

/-- Choose one duration attaining the minimum. There is no uniqueness
assumption and no continuity assertion for this choice. -/
def minimizer (x : Placement E) := (minimum_exists M x).choose

def leastEnergy (x : Placement E) := energy M x (minimizer M x)

theorem minimizes (x : Placement E) :
    0 < minimizer M x ∧ leastEnergy M x < 0 ∧
    ∀ t > 0, leastEnergy M x ≤ energy M x t :=
  (minimum_exists M x).choose_spec

lemma fixed_cont {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : Placement E => energy M y t) :=
  (joint M).comp (continuous_id.prodMk (continuous_const (y := (⟨t,ht⟩ : Ioi (0:ℝ)))))

theorem leastEnergy_cont : Continuous (leastEnergy (E := E) M) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨ht,hn,hmin⟩ := minimizes M x
  apply tendsto_order.mpr
  constructor
  · intro e he
    have hp := size_pos M x
    obtain ⟨i,hi,hi'⟩ := exists_between hp
    obtain ⟨l,hl,r,H⟩ := window M x (he.trans hn) hi
    let embed (t : Icc l r) : Ioi (0:ℝ) := ⟨t.val,hl.trans_le t.property.1⟩
    have hc : Continuous embed := continuous_subtype_val.subtype_mk _
    have hj : Continuous (fun z : Placement E × Icc l r => energy M z.1 z.2.val) :=
      (joint M).comp (continuous_fst.prodMk (hc.comp continuous_snd))
    have hu : ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set (Icc l r)), e < energy M y t.val := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      exact (hj.tendsto (x,t)).eventually
        (lt_mem_nhds (he.trans_le (hmin _ (hl.trans_le t.property.1))))
    filter_upwards [hu,(size_cont M).continuousAt.eventually (lt_mem_nhds hi')] with y hy hy'
    by_contra! h
    have hw := H y hy'.le (minimizer M y) (minimizes M y).1 h
    exact h.not_gt (hy ⟨_,Ioo_subset_Icc_self hw⟩ (mem_univ _))
  intro e he
  filter_upwards [(fixed_cont M ht).continuousAt.eventually (gt_mem_nhds he)] with y hy
  exact ((minimizes M y).2.2 _ ht).trans_lt hy

end ThreeBody.Placement
