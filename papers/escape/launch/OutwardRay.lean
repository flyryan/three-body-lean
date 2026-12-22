import OutwardBounds
import TailFixedPropagate
import ThreeBody.ContinueTime

/-! Compact continuation on every bounded time interval, followed by
gluing on open overlaps. We use the generic continuation machinery from
the main library, with the Escape package's own relative vector field. -/
namespace Three.Outward
noncomputable section
open RealPhase RealPhase.Data Set Filter Topology Metric ThreeBody.Release

variable {m : Data} {q v : Point} {d a t : ℝ} {I J : Set ℝ} {z w : ℝ → State}

lemma Start.regular (h : Start m q v d a) : RealPhase.regular (q,v) := by
  intro e
  obtain ⟨i,p,_⟩ := h.away e
  exact ((h.gap.trans p).trans_le ((le_abs_self _).trans (coord q e i))).ne'

lemma lower (c : m.Motion I z) (o : 0 ∈ I) (init : z 0 = (q,v))
    (h : Start m q v d a) (ht : t ∈ I) (p : 0 ≤ t) :
    ∀ e, d*(1+t) < RealPhase.dist (z t).1 e :=
  separation h p (position c o ht p init fun _ j =>
    (deviation c o init h (c.interval.Icc_subset o ht (Ico_subset_Icc_self j)) j.1).le)

private def reaches (m : Data) (x : State) (t : ℝ) (z : ℝ → State) :=
  0 ≤ t ∧ z 0 = x ∧ ∃ I, m.Motion I z ∧ 0 ∈ I ∧ t ∈ I

private lemma extend {x : State} {b : ℝ} (r : reaches m x t z) (p : 0 < b)
    (eq : w 0 = z t)
    (step : ∀ u ∈ Icc 0 b, regular (w u) ∧ HasDerivAt w (m.drift (w u)) u) :
    reaches m x (t+b/2) (splice z w t) := by
  obtain ⟨ht,init,I,c,o,i⟩ := r
  let U := (I ∪ Ico t (t+b)) ∩ Iio (t+b)
  have op : IsOpen U := by
    have e : I ∪ Ico t (t+b) = I ∪ Ioo t (t+b) := by
      ext s
      simp only [mem_union, mem_Ico, mem_Ioo]
      rcases lt_trichotomy s t with g|rfl|g
      · simp [g.not_ge, g.not_gt]
      · simp [i]
      · simp [g, g.le]
    unfold U
    rw [e]
    exact (c.op.union isOpen_Ioo).inter isOpen_Iio
  have con : IsPreconnected U :=
    ((c.interval.union t i (left_mem_Ico.mpr (by linarith)) isPreconnected_Ico).ordConnected.inter
      ordConnected_Iio).isPreconnected
  refine ⟨by linarith, (before z w ht).trans init, U, ⟨op,con,?_,?_⟩,
    ⟨Or.inl o,show 0 < t+b by linarith⟩, ⟨Or.inr ⟨by linarith,by linarith⟩,
      show t+b/2 < t+b by linarith⟩⟩
  · intro s hs
    rcases lt_or_ge s t with l|l
    · rw [before z w l.le]
      exact c.ok _ (hs.1.resolve_right fun u => l.not_ge u.1)
    rw [after eq l]
    exact (step _ ⟨sub_nonneg.mpr l,sub_le_iff_le_add'.mpr (le_of_lt hs.2)⟩).1
  intro s hs
  rcases lt_or_ge s t with l|l
  · rw [before z w l.le]
    exact (c.dif s (hs.1.resolve_right fun u => l.not_ge u.1)).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds l) fun _ u => before z w u)
  exact splice_derivative ⟨ht.trans l,le_of_lt hs.2⟩ eq
    (fun u hu => c.dif u (c.interval.Icc_subset o i hu)) (fun u hu => (step u hu).2)

private lemma closed_gap (d : ℝ) :
    IsClosed {x : State | ∀ e, d ≤ RealPhase.dist x.1 e} := by
  rw [ofPred_forall]
  apply isClosed_iInter
  intro e
  have col (i : Fin 3) : Continuous (fun x : State => edgeAt x.1 e i) := by
    cases e <;> simp only [at_z,Pi.add_apply,at_x,at_y] <;> fun_prop
  exact isClosed_le continuous_const
    ((((col 0).mul (col 0)).add ((col 1).mul (col 1))).add ((col 2).mul (col 2))).sqrt

private theorem through (h : Start m q v d a) (L : ℝ) :
    ∃ t z, reaches m (q,v) t z ∧ L < t := by
  obtain ⟨I,z,o,init,c⟩ := m.launch h.regular
  have start : ∃ t z, reaches m (q,v) t z := ⟨0,z,le_rfl,init,I,c,o,o⟩
  let R := ‖q‖ + (|L|+1)*(a+‖v‖)
  have compact := (isCompact_closedBall (0 : State) R).inter_right (closed_gap d)
  by_contra! bad
  refine bounded_extension (L := L) compact start ?_ ?_
  · intro t y r
    have bound := bad t y r
    obtain ⟨p,e,J,f,i,j⟩ := r
    refine ⟨bound,?_,fun k => le_trans ?_ (lower f i e h j p k).le⟩
    · have pos := h.budget
      have vel (u) (hu : u ∈ Icc 0 t) :=
        (deviation f i e h (f.interval.Icc_subset i j hu) hu.1).le
      have b := position f i j p e fun u hu => vel u (Ico_subset_Icc_self hu)
      have h₁ := (norm_sub_norm_le _ _).trans b
      have h₂ := norm_sub_norm_le (y t).1 (t • v)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p] at h₂
      have h₃ := (norm_sub_norm_le _ _).trans (vel t (right_mem_Icc.mpr p))
      have h₄ := mul_le_mul_of_nonneg_right (bound.trans (le_abs_self L))
        (add_nonneg pos.le (norm_nonneg v))
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      unfold R
      constructor
      · linarith only [h₁,h₂,h₄,pos,norm_nonneg v]
      · linarith only [h₃,norm_nonneg q,mul_nonneg (abs_nonneg L)
          (add_nonneg pos.le (norm_nonneg v))]
    nlinarith only [mul_nonneg h.gap.le p]
  intro x hx
  have ok : regular x := fun e => (h.gap.trans_le (hx.2 e)).ne'
  obtain ⟨b,p,w⟩ := flow_near (m.drift_smooth ok) (open_regular ok)
  refine ⟨b/2,half_pos p,?_⟩
  filter_upwards [w] with u hu
  obtain ⟨y,eq,step⟩ := hu
  exact fun _ _ g i => .inr ⟨_,extend g p (eq.trans i.symm) step⟩

private lemma restrict (c : m.Motion I z) (op : IsOpen J) (con : IsPreconnected J)
    (u : J ⊆ I) : m.Motion J z :=
  ⟨op,con,fun t i => c.ok t (u i),fun t i => c.dif t (u i)⟩

private lemma agree (c : m.Motion I z) (f : m.Motion J w)
    (i : 0 ∈ I) (j : 0 ∈ J) (e : z 0 = w 0) (s : t ∈ I) (u : t ∈ J) : z t = w t := by
  have op := c.op.inter f.op
  have con := (c.interval.ordConnected.inter f.interval.ordConnected).isPreconnected
  exact TailFixed.same (restrict c op con inter_subset_left) (restrict f op con inter_subset_right)
    ⟨i,j⟩ ⟨s,u⟩ e

theorem ray (h : Start m q v d a) :
    ∃ I z, m.Motion I z ∧ z 0 = (q,v) ∧ Ici 0 ⊆ I := by
  classical
  choose T z r lt using through h
  choose J c o k using fun s => (r s).2.2
  let I := ⋃ s, J s
  have cover : Ici 0 ⊆ I := fun s i =>
    mem_iUnion.mpr ⟨s,(c s).interval.Icc_subset (o s) (k s) ⟨i,(lt s).le⟩⟩
  have all (t) (i : t ∈ I) : ∃ s, t ∈ J s := mem_iUnion.mp i
  let y (t : ℝ) := if i : t ∈ I then z (all t i).choose t else (q,v)
  have match_on (s t) (j : t ∈ J s) : y t = z s t := by
    have i : t ∈ I := mem_iUnion.mpr ⟨s,j⟩
    rw [show y t = z (all t i).choose t from dite_eq_left i]
    exact agree (c _) (c s) (o _) (o s) ((r _).2.1.trans (r s).2.1.symm)
      (all t i).choose_spec j
  refine ⟨I,y,⟨isOpen_iUnion fun s => (c s).op,?_,?_,?_⟩,
    (match_on 0 0 (o 0)).trans (r 0).2.1,cover⟩
  · exact isPreconnected_iUnion ⟨0,mem_iInter.mpr o⟩ (fun s => (c s).interval)
  · intro t i
    obtain ⟨s,j⟩ := all t i
    rw [match_on s t j]
    exact (c s).ok t j
  intro t i
  obtain ⟨s,j⟩ := all t i
  rw [match_on s t j]
  exact ((c s).dif t j).congr_of_eventuallyEq
    (eventually_of_mem ((c s).op.mem_nhds j) (match_on s))

end
end Three.Outward
