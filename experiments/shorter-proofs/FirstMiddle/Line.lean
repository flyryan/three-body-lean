module

public import FirstMiddle.Exit

/-! # The first alignment

Apply the exit theorem to the signed test given by the Gram determinant.
A contact is impossible on the compact set. Uniqueness of ordinary solutions
identifies the first alignment obtained from any two continuations.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t δ : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Metric

lemma speed_lower (M : Masses) (hv : M.center V = 0) :
    leastMass M * ‖V‖^2 ≤ M.spread V := by
  have hc := M.centered_formula V
  rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hc
  have h₁ := mul_nonneg M.h₁.le (sq_nonneg ‖V.1‖)
  have h₂ := mul_nonneg M.h₂.le (sq_nonneg ‖V.2.1‖)
  have h₃ := mul_nonneg M.h₃.le (sq_nonneg ‖V.2.2‖)
  have hw : leastMass M ≤ M.m₂ ∧ leastMass M ≤ M.m₃ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  rw [Prod.norm_def,Prod.norm_def]
  rcases le_total ‖V.1‖ (max ‖V.2.1‖ ‖V.2.2‖) with h|h
  · rw [max_eq_right h]
    rcases le_total ‖V.2.1‖ ‖V.2.2‖ with w|w
    · rw [max_eq_right w]
      linarith only [hc,h₁,h₂,mul_le_mul_of_nonneg_right hw.2 (sq_nonneg ‖V.2.2‖)]
    rw [max_eq_left w]
    linarith only [hc,h₁,h₃,mul_le_mul_of_nonneg_right hw.1 (sq_nonneg ‖V.2.1‖)]
  rw [max_eq_left h]
  have hw₁ : leastMass M ≤ M.m₁ := min_le_left _ _
  linarith only [hc,h₂,h₃,mul_le_mul_of_nonneg_right hw₁ (sq_nonneg ‖V.1‖)]

def vmax (M : Masses) (δ : ℝ) := √(2*allForces M/(leastMass M*δ))

lemma Drop.velocity_bound (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (hδ : 0 < δ) (hs : δ ≤ ‖x (q t)‖)
    (ha : d23 (q t) < d12 (q t)) (hb : d12 (q t) < d13 (q t)) :
    ‖v t‖ ≤ vmax M δ := by
  have hp := least_pos M
  rw [vmax,Real.le_sqrt (norm_nonneg _) (by have := all_pos M;positivity),
    le_div_iff₀ (mul_pos hp hδ)]
  calc
    _ = leastMass M*‖v t‖^2*δ := by ring
    _ ≤ M.spread (v t) * ‖x (q t)‖ :=
      mul_le_mul (speed_lower M (H.stationary ht)) hs hδ.le
        ((mul_nonneg hp.le (sq_nonneg _)).trans (speed_lower M (H.stationary ht)))
    _ ≤ _ := H.speed_limit ht ha.le (ha.trans hb).le

lemma Drop.travel (H : Drop M T q v) {k : ℝ} (hr : r ∈ Icc 0 T)
    (hv : ∀ t ∈ Icc r T, ‖v t‖ ≤ k) : ‖q T-q r‖ ≤ k*(T-r) := by
  have hd (s : ℝ) (hs : s ∈ Icc r T) := H.speed s ⟨hr.1.trans hs.1,hs.2⟩
  exact norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => hv s (Ico_subset_Icc_self hs)) T (right_mem_Icc.mpr hr.2)

def safeSet (E : Type*) [NormedAddCommGroup E] (δ R : ℝ) : Set (State E) :=
  closedBall (0:State E) R ∩ ({z | δ ≤ ‖z.1.2.1-z.1.1‖} ∩
    ({z | δ ≤ ‖z.1.2.2-z.1.2.1‖} ∩ {z | δ ≤ ‖z.1.2.2-z.1.1‖}))

omit [InnerProductSpace ℝ E] in
lemma safe_compact [ProperSpace E] (δ R : ℝ) : IsCompact (safeSet E δ R) := by
  refine (isCompact_closedBall _ _).inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
    exact isClosed_le continuous_const (by fun_prop)

omit [InnerProductSpace ℝ E] in
lemma safe_regular {R : ℝ} (hδ : 0 < δ) {z : State E} (hz : z ∈ safeSet E δ R) :
    Sundman.ordinary z.1 := by
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  exact ⟨hδ.trans_le hz.2.1,hδ.trans_le hz.2.2.1,hδ.trans_le hz.2.2.2⟩

variable {z : ℝ → State E}

def phase (q v : ℝ → Bodies E) := fun t => (q t,v t)
def area (z : State E) := ‖leftGap z.1‖^2 * ‖rightGap z.1‖^2 - ⟪leftGap z.1,rightGap z.1⟫^2
def regular (z : State E) := Sundman.ordinary z.1

lemma area_cont : Continuous (area (E := E)) := by unfold area leftGap rightGap;fun_prop

omit [InnerProductSpace ℝ E] in
lemma regular_near {p : State E} (hp : regular p) : ∀ᶠ w in 𝓝 p, regular w := by
  have h : ContinuousAt (fun z : State E => z.1) p := continuousAt_fst
  have a := h.snd.fst.sub h.fst
  have b := h.snd.snd.sub h.snd.fst
  unfold regular Sundman.ordinary Gaps.regular at hp
  filter_upwards [a.norm.eventually (lt_mem_nhds hp.1),b.norm.eventually (lt_mem_nhds hp.2.1),
    (a.add b).norm.eventually (lt_mem_nhds hp.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

lemma Drop.own (H : Drop M r q v) : Extension (field M) area r (phase q v) r (phase q v) :=
  ⟨le_rfl,fun _ _ => rfl,H.rank,fun u hu => (H.speed u hu).prodMk (H.newton u hu)⟩

lemma Drop.extend (H : Drop M r q v) (G : Extension (field M) area r (phase q v) T z) :
    Drop M T (fun s => (z s).1) (fun s => (z s).2) := by
  have he := G.agrees (left_mem_Icc.mpr H.time.le)
  exact ⟨H.time.trans_le G.length,(congrArg Prod.snd he).trans H.rest,G.positive,
    fun u hu => (G.motion u hu).fst,fun u hu => (G.motion u hu).snd⟩

def Strong (M : Masses) (Q V : Bodies E) :=
  gap Q < 0 ∧ 0 ≤ imbalance M Q V ∧ impulse M Q V < 0

lemma Strong.committed {Q V : Bodies E} (h : Strong M Q V) : Committed M Q V :=
  ⟨h.1,h.2.1,h.2.2.le⟩

def radiusAt (M : Masses) (r : ℝ) (Q V : Bodies E) :=
  let k := vmax M (clearance M (impulse M Q V))
  max (‖Q‖ + k*((r-(A M Q V)⁻¹)-r)) k

theorem Drop.bound_end (H : Drop M T q v) (hg : Guard M (q 0)) (hr : r ∈ Ioc 0 T)
    (hc : Strong M (q r) (v r)) :
    T ≤ r-(A M (q r) (v r))⁻¹ ∧
    (q T,v T) ∈ safeSet E (clearance M (impulse M (q r) (v r))) (radiusAt M r (q r) (v r)) := by
  have hd := H.deadline hr
  have hδ := clearance_pos M hc.2.2.ne
  have hs {t : ℝ} (ht : t ∈ Icc r T) := H.separation hg (Ioc_subset_Icc_self hr) hc.committed ht
  let k := vmax M (clearance M (impulse M (q r) (v r)))
  have hv (s : ℝ) (hu : s ∈ Icc r T) : ‖v s‖ ≤ k := by
    obtain ⟨hl,ha,hb⟩ := hs hu
    exact H.velocity_bound ⟨hr.1.le.trans hu.1,hu.2⟩ hδ hl ha hb
  have hm := H.travel (Ioc_subset_Icc_self hr) hv
  obtain ⟨hl,ha,hb⟩ := hs (right_mem_Icc.mpr hr.2)
  have hy : ‖x (q T)‖ ≤ ‖(q T).2.1-(q T).1‖ := le_of_sq_le_sq ha.le (norm_nonneg _)
  have hz : ‖x (q T)‖ ≤ ‖(q T).2.2-(q T).1‖ := le_of_sq_le_sq (ha.trans hb).le (norm_nonneg _)
  refine ⟨hd.le,?_,hl.trans hy,hl,hl.trans hz⟩
  rw [Metric.mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def]
  apply max_le_max _ (hv T (right_mem_Icc.mpr hr.2))
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hd.le r) (show 0 ≤ k from sqrt_nonneg _)
  change ‖q T‖ ≤ ‖q r‖ + k * _
  linarith only [hh,hm,norm_le_norm_sub_add (q T) (q r)]

theorem Drop.window (H : Drop M r q v) (hg : Guard M (q 0)) (hc : Strong M (q r) (v r))
    (G : Extension (field M) area r (phase q v) T z) :
    T ≤ r-(A M (q r) (v r))⁻¹ ∧
    z T ∈ safeSet E (clearance M (impulse M (q r) (v r))) (radiusAt M r (q r) (v r)) := by
  have hh := H.extend G
  have h₀ : z 0 = (q 0,v 0) := G.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z r = (q r,v r) := G.agrees (right_mem_Icc.mpr H.time.le)
  have hb := hh.bound_end (by rw [h₀];exact hg) (r := r) ⟨H.time,G.length⟩
    (by rw [h₁];exact hc)
  rw [h₁] at hb
  exact hb

theorem Drop.arrives [ProperSpace E] (H : Drop M r q v) (hg : Guard M (q 0))
    (hc : Strong M (q r) (v r)) : ∃ T z, Reaches (field M) area regular r (phase q v) T z := by
  have hp := clearance_pos M hc.2.2.ne
  exact regular_exit H.time.le area_cont (fun _ h => Sundman.ordinary_triangle M h)
    H.own (safe_compact _ _) (fun _ _ G => H.window hg hc G)
    (fun _ hz => field_regular M (safe_regular hp hz))
    (fun _ hz => regular_near (safe_regular hp hz))

lemma Drop.restrict_to (H : Drop M r q v)
    (G : Reaches (field M) area regular r (phase q v) T z) (ht : t ∈ Ico r T) :
    Drop M t (fun s => (z s).1) (fun s => (z s).2) := by
  exact H.extend ⟨ht.1,G.agrees,fun u hu => G.positive u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => G.motion u ⟨hu.1,hu.2.trans ht.2.le⟩⟩

theorem Drop.before_line (H : Drop M r q v) (hg : Guard M (q 0)) (hc : Strong M (q r) (v r))
    (G : Reaches (field M) area regular r (phase q v) T z) (ht : t ∈ Ico r T) :
    d23 (z t).1 < d12 (z t).1 ∧ d12 (z t).1 < d13 (z t).1 := by
  have hh := H.restrict_to G ht
  have h₀ : z 0 = (q 0,v 0) := G.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z r = (q r,v r) := G.agrees (right_mem_Icc.mpr H.time.le)
  exact (hh.separation (by rw [h₀];exact hg) (r := r) ⟨H.time.le,ht.1⟩
    (by rw [h₁];exact hc.committed) (right_mem_Icc.mpr ht.1)).2

theorem Drop.at_line (H : Drop M r q v) (hg : Guard M (q 0)) (hc : Strong M (q r) (v r))
    (G : Reaches (field M) area regular r (phase q v) T z) :
    d23 (z T).1 ≤ d12 (z T).1 ∧ d12 (z T).1 ≤ d13 (z T).1 := by
  have hh : ContinuousAt (fun s => (z s).1) T :=
    (G.motion T (right_mem_Icc.mpr (H.time.trans G.length).le)).continuousAt.fst
  have ha := (hh.snd.fst.sub hh.fst).norm.pow 2
  have hb := (hh.snd.snd.sub hh.snd.fst).norm.pow 2
  have hd := (hh.snd.snd.sub hh.fst).norm.pow 2
  have hm : ∀ᶠ t in 𝓝[<] T, d23 (z t).1 < d12 (z t).1 ∧ d12 (z t).1 < d13 (z t).1 :=
    by filter_upwards [Ico_mem_nhdsLT G.length] with u hu using H.before_line hg hc G hu
  exact ⟨le_of_tendsto_of_tendsto (hb.continuousWithinAt (s := Iio T))
    ha.continuousWithinAt (hm.mono fun _ h => h.1.le),
    le_of_tendsto_of_tendsto (ha.continuousWithinAt (s := Iio T))
    hd.continuousWithinAt (hm.mono fun _ h => h.2.le)⟩

theorem continuous_release [CompleteSpace E] (M : Masses) (hq : triangle Q)
    {P : State E → Prop} (hp : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), P z) :
    ∃ T : ℝ, 0 < T ∧ ∃ f : Bodies E → ℝ → State E, ContinuousAt (fun X => f X T) Q ∧
      ∀ᶠ X in 𝓝 Q, (f X 0).1 = X ∧
        Drop M T (fun t => (f X t).1) (fun t => (f X t).2) ∧ ∀ t ∈ Icc 0 T, P (f X t) := by
  have hq' : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), triangle z.1 :=
    (continuous_fst.tendsto (Q,(0:Bodies E))).eventually (nearby_triangle hq)
  obtain ⟨T,hT,α,hα,h⟩ := flow_family (field_smooth M hq) (hq'.and hp)
  have hpair : Tendsto (fun X : Bodies E => (X,(0:Bodies E))) (𝓝 Q) (𝓝 (Q,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨T,hT,fun X => α (X,0),hα.tendsto.comp hpair,?_⟩
  filter_upwards [hpair.eventually h] with X hX
  exact ⟨congrArg Prod.fst hX.1,⟨hT,congrArg Prod.snd hX.1,fun t ht => (hX.2 t ht).1.1,
    fun t ht => (hX.2 t ht).2.fst,fun t ht => (hX.2 t ht).2.snd⟩,
    fun t ht => (hX.2 t ht).1.2⟩

/-! ## Identifying the middle body -/

def Middle (Q : Bodies E) := ∃ k : ℝ, 0 < k ∧ rightGap Q = k • leftGap Q

theorem line_inner {u w : E} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖)
    (he : ‖u‖^2 * ‖w‖^2 - ⟪u,w⟫^2 = 0)
    (ha : ‖u‖^2 ≤ ‖u+w‖^2) (hb : ‖w‖^2 ≤ ‖u+w‖^2) : 0 < ⟪u,w⟫ := by
  rw [norm_add_sq_real] at ha hb
  by_contra! h
  have hp : 0 < ‖u‖^2 * ‖w‖^2 := mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hw)
  have hh : 0 ≤ -2 * ⟪u,w⟫ := by linarith
  have hx : -2 * ⟪u,w⟫ ≤ ‖u‖^2 := by linarith
  have hy : -2 * ⟪u,w⟫ ≤ ‖w‖^2 := by linarith
  nlinarith only [hp,he,mul_le_mul hx hy hh (sq_nonneg _)]

theorem same_ray {u w : E} (hu : 0 < ‖u‖) (hh : 0 < ⟪u,w⟫)
    (he : ‖u‖^2 * ‖w‖^2 - ⟪u,w⟫^2 = 0) : ∃ k : ℝ, 0 < k ∧ w = k • u := by
  refine ⟨⟪u,w⟫/‖u‖^2,div_pos hh (sq_pos_of_pos hu),sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm w u]
  field_simp
  rw [real_inner_comm u w]
  nlinarith only [he]

theorem middle_of_largest (ho : Sundman.ordinary Q) (he : area (Q,V) = 0)
    (ha : d12 Q ≤ d13 Q) (hb : d23 Q ≤ d13 Q) :
    Middle Q ∧ d12 Q < d13 Q ∧ d23 Q < d13 Q := by
  unfold d13 at *
  rw [← gap_sum] at *
  have hh := line_inner ho.1 ho.2.1 he ha hb
  refine ⟨same_ray ho.1 hh he,?_⟩
  change ‖leftGap Q‖^2 < _ ∧ ‖rightGap Q‖^2 < _
  rw [norm_add_sq_real]
  constructor <;> nlinarith only [hh,sq_nonneg ‖leftGap Q‖,sq_nonneg ‖rightGap Q‖]

/-- The bodies start at rest. The equations hold throughout the closed
interval, with no collisions. The first zero of area is the endpoint. -/
structure FirstLine (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  ordinary : ∀ u ∈ Icc 0 T, Sundman.ordinary (q u)
  speed : ∀ u ∈ Icc 0 T, HasDerivAt q (v u) u
  newton : ∀ u ∈ Icc 0 T, HasDerivAt v (M.accel (q u)) u
  rank : ∀ u ∈ Ico 0 T, triangle (q u)
  finish : area (q T,v T) = 0

lemma FirstLine.earlier (H : FirstLine M T q v) (ht : t ∈ Ioo 0 T) : Drop M t q v :=
  ⟨ht.1,H.rest,fun u hu => H.rank u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => H.speed u ⟨hu.1,hu.2.trans ht.2.le⟩,
    fun u hu => H.newton u ⟨hu.1,hu.2.trans ht.2.le⟩⟩

lemma FirstLine.not_triangle (H : FirstLine M T q v) : ¬triangle (q T) :=
  not_lt.mpr H.finish.le

theorem FirstLine.unique {p w : ℝ → Bodies E} (H : FirstLine M T q v)
    (G : FirstLine M r p w) (he : q 0 = p 0) :
    T = r ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have hs : Icc 0 (min T r) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (min_le_left _ _)
  have ht : Icc 0 (min T r) ⊆ Icc 0 r := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hu := unique_regular (F := field M) (f := phase q v) (g := phase p w)
    (a := 0) (b := min T r)
    (fun t h => (H.speed t (hs h)).prodMk (H.newton t (hs h)))
    (fun t h => (G.speed t (ht h)).prodMk (G.newton t (ht h)))
    (fun t h => field_regular M (H.ordinary t (hs h)))
    (fun t h => field_regular M (G.ordinary t (ht h)))
    (by unfold phase;rw [H.rest,G.rest,he])
  rcases lt_trichotomy T r with h|h|h
  · rw [min_eq_left h.le] at hu
    have he' : q T = p T := congrArg Prod.fst (hu (right_mem_Icc.mpr H.time.le))
    exact (H.not_triangle (he'.symm ▸ G.rank T ⟨H.time.le,h⟩)).elim
  · rw [min_eq_left h.le] at hu
    exact ⟨h,fun _ ha => congrArg Prod.fst (hu ha),fun _ ha => congrArg Prod.snd (hu ha)⟩
  rw [min_eq_right h.le] at hu
  have he' : q r = p r := congrArg Prod.fst (hu (right_mem_Icc.mpr G.time.le))
  exact (G.not_triangle (he' ▸ H.rank r ⟨G.time.le,h⟩)).elim

def Lands (M : Masses) (X : Bodies E) :=
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ Middle (q T) ∧ d12 (q T) < d13 (q T) ∧
    d23 (q T) < d13 (q T)

theorem Drop.terminal [ProperSpace E] (H : Drop M r q v) (hg : Guard M (q 0))
    (hc : Strong M (q r) (v r)) : Lands M (q 0) := by
  obtain ⟨T,z,G⟩ := H.arrives hg hc
  have ht := H.time.trans G.length
  have hz : z 0 = (q 0,v 0) := G.agrees (left_mem_Icc.mpr H.time.le)
  obtain ⟨hb,ha⟩ := H.at_line hg hc G
  exact ⟨T,fun s => (z s).1,fun s => (z s).2,congrArg Prod.fst hz,
    ⟨ht,(congrArg Prod.snd hz).trans H.rest,G.ordinary,
      fun u hu => (G.motion u hu).fst,fun u hu => (G.motion u hu).snd,G.positive,G.finish⟩,
    middle_of_largest (G.ordinary T (right_mem_Icc.mpr ht.le)) G.finish ha (hb.trans ha)⟩

lemma area_cycle (Q V : Bodies E) :
    area (Relabel.cycle Q,Relabel.cycle V) = area (Q,V) := by
  have hx : leftGap (Relabel.cycle Q) = rightGap Q := rfl
  have hy : rightGap (Relabel.cycle Q) = -(leftGap Q+rightGap Q) := by
    rw [gap_sum,neg_sub]
    rfl
  unfold area
  dsimp only
  rw [hx,hy,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm (rightGap Q) (leftGap Q)]
  ring

lemma area_flip (Q V : Bodies E) :
    area (Relabel.flip Q,Relabel.flip V) = area (Q,V) := by
  have hx : leftGap (Relabel.flip Q) = leftGap Q+rightGap Q := by rw [gap_sum];rfl
  have hy : rightGap (Relabel.flip Q) = -rightGap Q := by unfold rightGap Relabel.flip;simp
  unfold area
  dsimp only
  rw [hx,hy,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_left,real_inner_self_eq_norm_sq]
  ring

omit [InnerProductSpace ℝ E] in
lemma ordinary_cycle (h : Sundman.ordinary Q) : Sundman.ordinary (Relabel.cycle Q) := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths h
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  unfold leftGap rightGap Relabel.cycle
  dsimp only
  rw [norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1]
  exact ⟨hb,hc,ha⟩

omit [InnerProductSpace ℝ E] in
lemma ordinary_flip (h : Sundman.ordinary Q) : Sundman.ordinary (Relabel.flip Q) := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths h
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  unfold leftGap rightGap Relabel.flip
  dsimp only
  rw [norm_sub_rev Q.2.1 Q.2.2]
  exact ⟨hc,hb,ha⟩

theorem FirstLine.cycle (H : FirstLine M T q v) :
    FirstLine (Relabel.next M) T (fun t => Relabel.cycle (q t))
      (fun t => Relabel.cycle (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => ordinary_cycle (H.ordinary t h),?_,?_,
    fun t h => Relabel.cycle_rank (H.rank t h),(area_cycle _ _).trans H.finish⟩
  · intro t ht
    have h := H.speed t ht
    exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)
  intro t ht
  rw [← Relabel.cycle_accel]
  have h := H.newton t ht
  exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

theorem FirstLine.reverse (H : FirstLine M T q v) :
    FirstLine (Relabel.reverse M) T (fun t => Relabel.flip (q t))
      (fun t => Relabel.flip (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => ordinary_flip (H.ordinary t h),?_,?_,
    fun t h => Relabel.flip_rank (H.rank t h),(area_flip _ _).trans H.finish⟩
  · intro t ht
    have h := H.speed t ht
    exact h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)
  intro t ht
  rw [← Relabel.flip_accel]
  have h := H.newton t ht
  exact h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)

omit [InnerProductSpace ℝ E] in
lemma flip_sides (Q : Bodies E) : d12 (Relabel.flip Q) = d13 Q ∧ d23 (Relabel.flip Q) = d23 Q ∧
    d13 (Relabel.flip Q) = d12 Q := by
  exact ⟨rfl,by unfold d23 Relabel.flip;dsimp only;rw [norm_sub_rev],rfl⟩

end ThreeBody.Release
