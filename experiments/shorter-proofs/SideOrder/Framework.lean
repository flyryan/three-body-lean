module

public import FirstMiddle.Conservation
public import FirstMiddle.Flow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation

/-! # Release, first alignment and changes of labels -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Scalene
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
end ThreeBody.Scalene

namespace ThreeBody.Relabel
variable {E : Type*}

def cycle (Q : Bodies E) : Bodies E := (Q.2.1,Q.2.2,Q.1)
def flip (Q : Bodies E) : Bodies E := (Q.1,Q.2.2,Q.2.1)
def next (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩
def reverse (M : Masses) : Masses :=
  ⟨M.m₁,M.m₃,M.m₂,M.G,M.h₁,M.h₃,M.h₂,M.grav⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V : Bodies E} {M : Masses} {T : ℝ} {q v : ℝ → Bodies E} {b : E}

lemma cycle_rank (h : triangle Q) : triangle (cycle Q) := by
  have h₁ : leftGap (cycle Q) = rightGap Q := rfl
  have h₂ : rightGap (cycle Q) = -(leftGap Q+rightGap Q) := by
    rw [gap_sum,neg_sub]
    rfl
  unfold triangle Variational.independent at *
  rw [h₁,h₂,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm (rightGap Q) (leftGap Q)]
  rw [real_inner_comm (rightGap Q) (leftGap Q)] at h
  linarith only [h]

lemma flip_rank (h : triangle Q) : triangle (flip Q) := by
  have h₁ : leftGap (flip Q) = leftGap Q+rightGap Q := by rw [gap_sum];rfl
  have h₂ : rightGap (flip Q) = -rightGap Q := by unfold rightGap flip; simp
  unfold triangle Variational.independent at *
  rw [h₁,h₂,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_left,
    real_inner_self_eq_norm_sq]
  linarith only [h]

lemma pull_swap (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [← neg_sub y x,pull,norm_neg,smul_neg,pull]

theorem cycle_accel (M : Masses) (Q : Bodies E) :
    cycle (M.accel Q) = (next M).accel (cycle Q) := by
  simp only [cycle,next,Masses.accel,pull_swap Q.1 Q.2.2,pull_swap Q.1 Q.2.1]
  ext <;> module

theorem flip_accel (M : Masses) (Q : Bodies E) :
    flip (M.accel Q) = (reverse M).accel (flip Q) := by
  simp only [flip,reverse,Masses.accel,pull_swap Q.2.1 Q.2.2]
  ext <;> module

end ThreeBody.Relabel

namespace ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def r12 (Q V : Bodies E) := ⟪leftGap Q,leftGap V⟫
def r13 (Q V : Bodies E) := ⟪Q.2.2-Q.1,V.2.2-V.1⟫
end ThreeBody.Round

namespace ThreeBody.Release
open ThreeBody.Uniform ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {T t s c : ℝ} {q v : ℝ → Bodies E}

abbrev State (E : Type*) := Bodies E × Bodies E

def field (M : Masses) (z : State E) : State E := (z.2,M.accel z.1)

lemma pull_smooth {g : Bodies E → E} (hg : ContDiffAt ℝ 1 g Q) (hn : 0 < ‖g Q‖) :
    ContDiffAt ℝ 1 (fun q => pull (g q)) Q := by
  have h := ((hg.norm ℝ (norm_pos_iff.mp hn)).pow 3).inv (pow_ne_zero 3 hn.ne')
  exact h.smul hg

theorem accel_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 M.accel Q := by
  unfold Sundman.ordinary Gaps.regular at h
  rw [gap_sum] at h
  have a := pull_smooth (g := fun q : Bodies E => q.2.1-q.1) (Q := Q) (by fun_prop) h.1
  have b := pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1) (Q := Q) (by fun_prop) h.2.1
  have c := pull_smooth (g := fun q : Bodies E => q.2.2-q.1) (Q := Q) (by fun_prop) h.2.2
  unfold Masses.accel
  fun_prop

theorem field_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 (field M) (Q,V) :=
  contDiffAt_snd.prodMk ((accel_regular M h).comp (Q,V) contDiffAt_fst)

theorem field_smooth (M : Masses) (hq : triangle Q) : ContDiffAt ℝ 1 (field M) (Q,V) := by
  exact field_regular M (Sundman.ordinary_triangle M hq)

theorem nearby_triangle (hq : triangle Q) : ∀ᶠ q in 𝓝 Q, triangle q := by
  unfold triangle Variational.independent leftGap rightGap at *
  exact (show Continuous (fun q : Bodies E =>
    ‖q.2.1-q.1‖^2 * ‖q.2.2-q.2.1‖^2 - ⟪q.2.1-q.1,q.2.2-q.2.1⟫^2) by
      fun_prop).continuousAt.eventually (lt_mem_nhds hq)

/-! ## Side comparisons -/

def gap (Q : Bodies E) := d12 Q - d13 Q
def rate (Q V : Bodies E) := 2*(r12 Q V-r13 Q V)
def curvature (M : Masses) (Q V : Bodies E) := 2*gap V+rate Q (M.accel Q)

lemma rate_rest (Q : Bodies E) : rate Q 0 = 0 := by simp [rate,r12,r13,leftGap]
lemma curvature_rest (M : Masses) (Q : Bodies E) : curvature M Q 0 = rate Q (M.accel Q) := by
  simp [curvature,gap,d12,d13]

omit [InnerProductSpace ℝ E] in
lemma gap_cont : Continuous (gap (E := E)) := by unfold gap d12 d13; fun_prop

lemma curvature_cont (M : Masses) (hq : triangle Q) (V : Bodies E) :
    ContinuousAt (fun z : State E => curvature M z.1 z.2) (Q,V) := by
  have ha : ContinuousAt (fun z : State E => M.accel z.1) (Q,V) :=
    (field_smooth M hq (V := V)).continuousAt.snd
  unfold curvature gap d12 d13 rate r12 r13 leftGap
  fun_prop

lemma arms_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => (q s).2.1-(q s).1) (V.2.1-V.1) t ∧
    HasDerivAt (fun s => (q s).2.2-(q s).1) (V.2.2-V.1) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) V.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) V.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) V.2.2 t := h.snd.snd
  exact ⟨h₂.sub h₁,h₃.sub h₁⟩

lemma Drop.gap_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => gap (q s)) (rate (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  convert! d.1.norm_sq.sub d.2.norm_sq using 1
  simp only [rate,r12,r13,leftGap]
  ring

lemma Drop.rate_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => rate (q s) (v s)) (curvature M (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  have a := arms_deriv (H.newton t ht)
  convert! (((d.1.inner ℝ a.1).sub
    (d.2.inner ℝ a.2)).const_mul 2) using 1
  simp only [curvature,rate,gap,r12,r13,leftGap,d12,d13,real_inner_self_eq_norm_sq]
  ring

/-- At equal arms only the difference of the base masses survives.
All quantities are in physical time. -/
theorem equal_arms (M : Masses) (he : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖) :
    curvature M Q 0 = M.G*(M.m₃-M.m₂)*d23 Q*
      ((‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.2.1‖^3)⁻¹) := by
  rw [curvature_rest,rate,r12,r13]
  have hb : Q.2.2-Q.2.1 = (Q.2.2-Q.1)-(Q.2.1-Q.1) := by abel
  unfold leftGap Masses.accel pull d23
  rw [hb]
  generalize Q.2.1-Q.1 = u, Q.2.2-Q.1 = w at he ⊢
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_comm w u,norm_sub_sq_real,he]
  ring

def scalene (Q : Bodies E) :=
  d12 Q ≠ d13 Q ∧ d12 Q ≠ d23 Q ∧ d13 Q ≠ d23 Q

/-- The three unordered comparisons, using squared lengths. A positive
product means that the same member of the pair is longer at both times. -/
def SameOrder (X Y : Bodies E) :=
  0 < gap X*gap Y ∧
  0 < (d23 X-d12 X)*(d23 Y-d12 Y) ∧
  0 < (d13 X-d23 X)*(d13 Y-d23 Y)

omit [InnerProductSpace ℝ E] in
lemma cycle_sides (Q : Bodies E) :
    d12 (Relabel.cycle Q) = d23 Q ∧ d23 (Relabel.cycle Q) = d13 Q ∧
    d13 (Relabel.cycle Q) = d12 Q := by
  unfold Relabel.cycle d12 d13 d23
  simp only [norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1,and_self]

omit [InnerProductSpace ℝ E] in
lemma cycle_scalene (h : scalene Q) : scalene (Relabel.cycle Q) := by
  obtain ⟨a,b,c⟩ := cycle_sides Q
  rw [scalene,a,b,c]
  exact ⟨h.2.1.symm,h.2.2.symm,h.1⟩

omit [InnerProductSpace ℝ E] in
lemma gap_cycle (Q : Bodies E) : gap (Relabel.cycle Q) = d23 Q-d12 Q := by
  rw [gap,(cycle_sides Q).1,(cycle_sides Q).2.2]

omit [InnerProductSpace ℝ E] in
lemma gap_twice (Q : Bodies E) : gap (Relabel.cycle (Relabel.cycle Q)) = d13 Q-d23 Q := by
  rw [gap_cycle,(cycle_sides Q).2.1,(cycle_sides Q).1]
def shift (Q : Bodies E) (u : ℝ) := (Q.1-u • rightGap Q,Q.2.1,Q.2.2)

lemma gap_inner (Q : Bodies E) :
    gap Q = -2*⟪leftGap Q,rightGap Q⟫-d23 Q := by
  unfold gap d12 d13 d23
  rw [← gap_sum,norm_add_sq_real]
  unfold leftGap rightGap
  ring

lemma gap_shift (Q : Bodies E) (u : ℝ) :
    gap (shift Q u) = gap Q - 2*u*d23 Q := by
  have h : leftGap (shift Q u) = leftGap Q + u • rightGap Q := by
    unfold leftGap shift; dsimp; abel
  rw [gap_inner,gap_inner,h,show rightGap (shift Q u) = rightGap Q from rfl,
    show d23 (shift Q u) = d23 Q from rfl,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold rightGap d23
  ring

lemma shift_tendsto (Q : Bodies E) (s : ℝ) :
    Tendsto (fun u => shift Q (s*u)) (𝓝[>] 0) (𝓝 Q) := by
  have hc : Continuous (fun u : ℝ => shift Q (s*u)) := by
    unfold shift
    fun_prop
  simpa [shift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

def phase (q v : ℝ → Bodies E) := fun t => (q t,v t)
def area (z : State E) := ‖leftGap z.1‖^2 * ‖rightGap z.1‖^2 - ⟪leftGap z.1,rightGap z.1⟫^2
def regular (z : State E) := Sundman.ordinary z.1
omit [InnerProductSpace ℝ E] in
lemma regular_near {p : State E} (hp : regular p) : ∀ᶠ w in 𝓝 p, regular w := by
  have h : ContinuousAt (fun z : State E => z.1) p := continuousAt_fst
  have a := h.snd.fst.sub h.fst
  have b := h.snd.snd.sub h.snd.fst
  unfold regular Sundman.ordinary Gaps.regular at hp
  filter_upwards [a.norm.eventually (lt_mem_nhds hp.1),b.norm.eventually (lt_mem_nhds hp.2.1),
    (a.add b).norm.eventually (lt_mem_nhds hp.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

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
