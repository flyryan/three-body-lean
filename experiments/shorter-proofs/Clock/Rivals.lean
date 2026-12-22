module

public import Triples

/-!
# A sufficient speed for complete separation

Let d be less than half the shortest initial distance. Inside the region
where all separations exceed d (1 + t), the acceleration of each body
is at most A / (1 + t)² with A = G (m₁ + m₂ + m₃) / d². The total error
in any free relative position is therefore at most 2 A t. A transverse
speed large enough to leave this margin prevents a first exit.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Scatter

open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d t T : ℝ} {X U : E}

def gap (P : Triple3) := min ‖a P‖ (min ‖b P‖ ‖c P‖)

lemma positive (P : Triple3) : 0 < gap P ↔ Sundman.ordinary P := by
  simp only [gap,lt_min_iff,norm_pos_iff,ordinary_edges,a,b,c]

lemma continuous_gap : Continuous gap := by
  unfold gap a b c
  fun_prop

def cost (M : Masses) (d : ℝ) := M.G * (M.total * (1 / d^2))

lemma nonneg (M : Masses) (d : ℝ) : 0 ≤ cost M d :=
  mul_nonneg M.grav.le (mul_nonneg M.total_pos.le (by positivity))

lemma pull_le {r : ℝ} (hr : 0 < r) (h : r ≤ ‖X‖) :
    ‖pull X‖ ≤ 1/r^2 := by
  have hx := hr.trans_le h
  rw [pull,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ = 1/‖X‖^2 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le h 2)

/-- One bound for all three components, with the maximum norm on triples. -/
lemma force (M : Masses) (hr : 0 < d) (h : d ≤ gap P) :
    ‖M.accel P‖ ≤ cost M d := by
  obtain ⟨u,v,w⟩ := le_min_iff.mp h |>.imp_right le_min_iff.mp
  unfold a at u
  unfold b at v
  unfold c at w
  rw [norm_sub_rev] at w
  have A := pull_le hr u
  have B := pull_le hr v
  have C := pull_le hr w
  simp only [Masses.accel,Prod.norm_def,max_le_iff,cost,norm_smul,Real.norm_eq_abs,
    abs_of_pos M.grav]
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have bound := show (0:ℝ) ≤ 1/d^2 by positivity
  refine ⟨mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le⟩
  all_goals
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,
      Masses.total]
    nlinarith only [mul_nonneg h₁.le bound,mul_nonneg h₂.le bound,mul_nonneg h₃.le bound,
      mul_le_mul_of_nonneg_left A h₁.le,mul_le_mul_of_nonneg_left A h₂.le,
      mul_le_mul_of_nonneg_left B h₂.le,mul_le_mul_of_nonneg_left B h₃.le,
      mul_le_mul_of_nonneg_left C h₁.le,mul_le_mul_of_nonneg_left C h₃.le]

/-- With the radial product fixed, this is a lower bound on relative speed. -/
def Fast (M : Masses) (d : ℝ) (X U : E) : Prop :=
  2*d < ‖X‖ ∧ 2*(d+2*cost M d)^2 + (⟪X,U⟫/d)^2 ≤ ‖U‖^2

structure Swift (M : Masses) (d : ℝ) (P V : Triple3) : Prop where
  pos : 0 < d
  first : Fast M d (a P) (a V)
  second : Fast M d (b P) (b V)
  third : Fast M d (c P) (c V)

lemma Fast.neg (h : Fast M d X U) : Fast M d X (-U) := by
  simpa only [Fast,norm_neg,inner_neg_right,neg_div,neg_sq] using h

lemma Swift.neg (h : Swift M d P V) : Swift M d P (-V) := by
  have reverse {x y : E} : -x - -y = -(x-y) := by abel
  refine ⟨h.pos,?_,?_,?_⟩
  · simpa only [a,Prod.fst_neg,Prod.snd_neg,reverse] using h.first.neg
  · simpa only [b,Prod.fst_neg,Prod.snd_neg,reverse] using h.second.neg
  · simpa only [c,Prod.fst_neg,Prod.snd_neg,reverse] using h.third.neg

lemma Fast.free (hp : 0 < d) (h : Fast M d X U) (t : ℝ) :
    d*(1+t)+2*(cost M d*t) < ‖X+t • U‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h₀ := pow_lt_pow_left₀ h.1 (by positivity) (show 2 ≠ 0 by decide)
  have h₁ := mul_le_mul_of_nonneg_left h.2 (sq_nonneg t)
  have h₂ := sq_nonneg (d+t*(⟪X,U⟫/d))
  have hr : d*(⟪X,U⟫/d) = ⟪X,U⟫ := mul_div_cancel₀ _ hp.ne'
  linear_combination h₀ + h₁ + h₂ + sq_nonneg (d-(d+2*cost M d)*t) +
    sq_nonneg d + 2*t*hr

lemma Swift.free (h : Swift M d P V) (t : ℝ) :
    d*(1+t)+2*(cost M d*t) < gap (P+t • V) := by
  have step (x y u v : E) : x+t • u - (y+t • v) = (x-y)+t • (u-v) := by module
  simpa only [gap,lt_min_iff,a,b,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    step] using And.intro (h.first.free h.pos t)
      (And.intro (h.second.free h.pos t) (h.third.free h.pos t))

lemma Swift.initial (h : Swift M d P V) : d < gap P := by simpa using h.free 0

lemma nearby (P Q : Triple3) : gap Q ≤ gap P + 2*‖Q-P‖ := by
  have edge {p q u v : E} (x : ‖q-p‖ ≤ ‖Q-P‖) (y : ‖v-u‖ ≤ ‖Q-P‖) :
      ‖q-v‖ ≤ ‖p-u‖ + 2*‖Q-P‖ := by
    have e : q-v = p-u + ((q-p)-(v-u)) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (by linarith)))
  have x := norm_fst_le (Q-P)
  have y := (norm_fst_le (Q-P).2).trans (norm_snd_le _)
  have z := (norm_snd_le (Q-P).2).trans (norm_snd_le _)
  unfold gap
  rw [← min_add_add_right,← min_add_add_right]
  exact min_le_min (edge y x) (min_le_min (edge z y) (edge x z))

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## The moving lower bound and continuation -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d t T : ℝ} {z : ℝ → State E}

/-- We do not assume collision avoidance for the finite arc. -/
structure Arc (M : Masses) (P V : Triple3) (T : ℝ) (z : ℝ → State E) : Prop where
  nonneg : 0 ≤ T
  start : z 0 = (P,V)
  law : ∀ u ∈ Icc 0 T, HasDerivAt z (field M (z u)) u

/-- If all gaps exceed d(1+s) up to time t, integrate A/(1+s)² twice. -/
lemma Arc.errors (g : Arc M P V T z) (hd : 0 < d) (ht : t ∈ Icc 0 T)
    (prior : ∀ s ∈ Ico 0 t, d*(1+s) < gap (z s).1) :
    ‖(z t).2 - V‖ ≤ cost M d ∧ ‖(z t).1 - t • V - P‖ ≤ cost M d*t := by
  let A := cost M d
  have body (s) (hs : s ∈ Icc 0 t) := g.law s ⟨hs.1,hs.2.trans ht.2⟩
  have hv (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => (z x).2 - V) (M.accel (z s).1) s :=
    (body s hs).snd.sub_const V
  have major (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => A - A/(1+x)) (A/(1+s)^2) s := by
    have hp : 0 < 1+s := by linarith only [hs.1]
    convert! ((hasDerivAt_const s A).div ((hasDerivAt_id' s).const_add 1) hp.ne').const_sub A using 1
    ring
  have acc (s) (hs : s ∈ Ico 0 t) : ‖M.accel (z s).1‖ ≤ A/(1+s)^2 := by
    have hp : 0 < 1+s := by linarith only [hs.1]
    refine (force M (mul_pos hd hp) (prior s hs).le).trans_eq ?_
    unfold A cost
    rw [mul_pow,← div_div]
    ring
  have v (s) (hs : s ∈ Icc 0 t) : ‖(z s).2 - V‖ ≤ A := by
    refine le_trans ?_ (sub_le_self A (div_nonneg (Scatter.nonneg M d) (show 0 ≤ 1+s by linarith only [hs.1])))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun x hx => (hv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp [g.start]) (fun x hx => (major x hx).continuousAt.continuousWithinAt)
      (fun x hx => (major x (Ico_subset_Icc_self hx)).hasDerivWithinAt) acc hs
  refine ⟨v t (right_mem_Icc.mpr ht.1),?_⟩
  have hq (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => (z x).1 - x • V) ((z s).2 - V) s := by
    have h₁ : HasDerivAt (fun x => (z x).1) (z s).2 s := (body s hs).fst
    exact HasDerivAt.sub h₁ (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const V)
  simpa only [g.start,zero_smul,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hq x hx).hasDerivWithinAt)
      (fun x hx => v x (Ico_subset_Icc_self hx)) t (right_mem_Icc.mpr ht.1)

lemma Arc.stays (g : Arc M P V T z) (h : Swift M d P V) (ht : t ∈ Icc 0 T) :
    d*(1+t) < gap (z t).1 := by
  let p (s : ℝ) := gap (z s).1 - d*(1+s)
  have hc : ContinuousOn p (Icc 0 T) := by
    have a : ContinuousOn z (Icc 0 T) := fun s hs => (g.law s hs).continuousAt.continuousWithinAt
    exact (continuous_gap.comp_continuousOn a.fst).sub (by fun_prop)
  by_contra! hn
  obtain ⟨s,hs,he,before⟩ := first_zero hc
    (by simpa only [p,g.start,add_zero,mul_one,sub_pos] using h.initial) ht (sub_nonpos.mpr hn)
  have hx := (g.errors h.pos ⟨hs.1.le,hs.2⟩
    (fun x i => sub_pos.mp (before x i))).2
  have hk := nearby (z s).1 (P+s • V)
  rw [norm_sub_rev] at hk
  rw [sub_sub,add_comm (s • V)] at hx
  exact (h.free s).not_ge (hk.trans
    (add_le_add (sub_eq_zero.mp he).le (mul_le_mul_of_nonneg_left hx (by norm_num))))

lemma Arc.ordinary (g : Arc M P V T z) (h : Swift M d P V) (ht : t ∈ Icc 0 T) :
    Sundman.ordinary (z t).1 :=
  (positive _).mp ((mul_pos h.pos (by linarith only [ht.1])).trans (g.stays h ht))

/-- On a bounded time interval all endpoints lie in one compact set away
from collisions. Local existence there rules out a last continuation time. -/
theorem Swift.through (h : Swift M d P V) (L : ℝ) :
    ∃ t z, Arc M P V t z ∧ L < t := by
  have ho : Sundman.ordinary P := (positive _).mp (h.pos.trans h.initial)
  have start : ∃ t z, Arc M P V t z := by
    obtain ⟨t,ht,hf⟩ := flow_near (field_regular (V := V) M ho)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    obtain ⟨w,hw,hw'⟩ := hf.self_of_nhds
    exact ⟨t,w,ht.le,hw,fun s hs => (hw' s hs).2⟩
  let R := ‖P‖+(|L|+1)*(cost M d+‖V‖)
  let K := closedBall (0 : State E) R ∩ {y | d ≤ gap y.1}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_gap.comp continuous_fst))
  by_contra! done
  refine bounded_extension (L := L) hk start ?_ ?_
  · intro t w g
    have ht := done t w g
    have hend := right_mem_Icc.mpr g.nonneg
    obtain ⟨hv,hq⟩ := g.errors h.pos hend (fun _ hx => g.stays h (Ico_subset_Icc_self hx))
    refine ⟨ht,?_,le_trans ?_ (g.stays h hend).le⟩
    · rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
      have ca := nonneg M d
      have hh := mul_le_mul_of_nonneg_right (ht.trans (le_abs_self L))
        (add_nonneg ca (norm_nonneg V))
      have h₁ := (norm_sub_norm_le ((w t).1 - t • V) P).trans hq
      have h₂ := norm_sub_norm_le (w t).1 (t • V)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg g.nonneg] at h₂
      unfold R
      constructor
      · linarith only [hh,h₁,h₂,ca,norm_nonneg V]
      · have hm := mul_nonneg (abs_nonneg L) (add_nonneg ca (norm_nonneg V))
        linarith only [hm,norm_nonneg P,(norm_sub_norm_le _ _).trans hv]
    · nlinarith only [mul_nonneg h.pos.le g.nonneg]
  · intro x hx
    have reg := (positive _).mp (h.pos.trans_le hx.2)
    obtain ⟨s,hs,hf⟩ := flow_near (field_regular (V := x.2) M reg)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    refine ⟨s,hs,?_⟩
    filter_upwards [hf] with y hy
    obtain ⟨u,hu,hu'⟩ := hy
    intro t w g e
    exact Or.inr ⟨splice w u t,add_nonneg g.nonneg hs.le,(before w u g.nonneg).trans g.start,
      fun _ i => splice_derivative i (hu.trans e.symm) g.law (fun v hv => (hu' v hv).2)⟩

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## Two half lines give one solution on the whole real axis -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d : ℝ}

/-- Local uniqueness makes the solution on a longer interval an extension
of every shorter one. No choice of time mesh enters the result. -/
lemma Swift.future (h : Swift M d P V) :
    ∃ y : ℝ → State E, y 0 = (P,V) ∧ ∀ t : ℝ, 0 ≤ t →
      d*(1+t) < gap (y t).1 ∧ HasDerivWithinAt y (field M (y t)) (Ici 0) t := by
  choose T z arc large using h.through
  let y := fun s => z s s
  have match_on (t : ℝ) : EqOn y (z t) (Icc 0 (T t)) := by
    intro u hu
    have left : Icc 0 u ⊆ Icc 0 (T u) := Icc_subset_Icc_right (large u).le
    have right : Icc 0 u ⊆ Icc 0 (T t) := Icc_subset_Icc_right hu.2
    have agree : EqOn (z u) (z t) (Icc 0 u) :=
      unique_regular (F := field M)
        (fun s hs => (arc u).law s (left hs)) (fun s hs => (arc t).law s (right hs))
        (fun _ hs => field_regular M ((arc u).ordinary h (left hs)))
        (fun _ hs => field_regular M ((arc t).ordinary h (right hs)))
        ((arc u).start.trans (arc t).start.symm)
    exact agree (right_mem_Icc.mpr hu.1)
  refine ⟨y,(arc 0).start,fun t ht => ?_⟩
  have ht' : t ∈ Icc 0 (T t) := ⟨ht,(large t).le⟩
  refine ⟨(arc t).stays h ht',?_⟩
  refine ((arc t).law t ht').hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (large t))]
    with u hu hu'
  exact match_on t ⟨hu,hu'⟩

private def backwards (w : ℝ → State E) (t : ℝ) : State E :=
  ((w (-t)).1,-(w (-t)).2)

private lemma reverse_law {w : ℝ → State E} {t : ℝ}
    (h : HasDerivWithinAt w (field M (w (-t))) (Ici 0) (-t)) :
    HasDerivWithinAt (backwards w) (field M (backwards w t)) (Iic 0) t := by
  have neg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Iic 0) t :=
    (hasDerivAt_id' t).neg.hasDerivWithinAt
  have hw := h.scomp t neg (fun u hu => neg_nonneg.mpr hu)
  rw [neg_one_smul] at hw
  have v : HasDerivWithinAt (fun s => (w (-s)).2) (-(M.accel (w (-t)).1)) (Iic 0) t := hw.snd
  have q : HasDerivWithinAt (fun s => (w (-s)).1) (-(w (-t)).2) (Iic 0) t := hw.fst
  have k := v.neg
  rw [neg_neg] at k
  exact q.prodMk k

theorem Swift.whole (h : Swift M d P V) :
    ∃ z : ℝ → State E, z 0 = (P,V) ∧ ∀ t, d*(1+|t|) < gap (z t).1 ∧
      HasDerivAt z (field M (z t)) t := by
  obtain ⟨u,u₀,hu⟩ := h.future
  obtain ⟨w,w₀,hw⟩ := h.neg.future
  let z := fun t : ℝ => if 0 ≤ t then u t else backwards w t
  have a : EqOn z u (Ici 0) := fun _ ht => ite_eq_left ht
  have b : EqOn z (backwards w) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with e|e
    · subst t; simp only [z,le_refl,ite_true,u₀,backwards,neg_zero,w₀,neg_neg]
    exact ite_eq_right e.not_ge
  have pos (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt z (field M (z t)) (Ici 0) t := by
    rw [a (show t ∈ Ici 0 from ht)]
    exact (hu t ht).2.congr_of_mem (fun _ hu => a hu) ht
  have neg (t : ℝ) (ht : t ≤ 0) :
      HasDerivWithinAt z (field M (z t)) (Iic 0) t := by
    rw [b (show t ∈ Iic 0 from ht)]
    exact (reverse_law (t := t) (hw (-t) (neg_nonneg.mpr ht)).2).congr_of_mem (fun _ hu => b hu) ht
  refine ⟨z,(a self_mem_Ici).trans u₀,fun t => ⟨?_,?_⟩⟩
  · rcases le_total 0 t with e|e
    · rw [abs_of_nonneg e,a (show t ∈ Ici 0 from e)]
      exact (hu t e).1
    rw [abs_of_nonpos e,b (show t ∈ Iic 0 from e)]
    exact (hw (-t) (neg_nonneg.mpr e)).1
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (neg t ht.le).hasDerivAt (ge_mem_nhds ht)
  · subst t
    exact ((neg 0 le_rfl).union (pos 0 le_rfl)).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  exact (pos t ht.le).hasDerivAt (le_mem_nhds ht)

end ThreeBody.Space.Sides.Scatter
end
end

/-!
## A classical solution on the real line is a maximal motion

The comparison motion may include binary encounters. Agreement of position
and velocity is open by ordinary uniqueness. It is closed because a limiting
point of agreement is itself an ordinary configuration.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release
open ThreeBody.Space.Congruence.Twin (centre)

variable {M : Masses} {P V : Triple3} {q v g : ℝ → Triple3} {t e d : ℝ} {D : Set ℝ}

structure Whole (M : Masses) (q v : ℝ → Triple3) : Prop where
  apart : ∀ t, Sundman.ordinary (q t)
  speed : ∀ t, HasDerivAt q (v t) t
  force : ∀ t, HasDerivAt v (M.accel (q t)) t

lemma center_speed (M : Masses) (h : HasDerivAt q V t) :
    HasDerivAt (fun u => M.center (q u)) (M.center V) t :=
  (centre M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma spread_velocity (M : Masses) (V : Triple3) :
    M.spread V = M.kinetic V - M.total * ‖M.center V‖^2 := by
  simp only [Masses.spread,Masses.relative,Masses.center,Masses.kinetic,
    ← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_right,
    real_inner_smul_right,real_inner_comm]
  have ht := M.total_pos
  field_simp
  unfold Masses.total
  ring

lemma spread_pos (M : Masses) (h : Sundman.ordinary P) : 0 < M.spread P := by
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  have ha := h.1
  unfold leftGap at ha
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  positivity

lemma Whole.energy (h : Whole M q v) (t : ℝ) :
    M.energyOf (q t) (v t) = M.energyOf (q 0) (v 0) := by
  have center (s : ℝ) : HasDerivAt (fun u => M.center (v u)) 0 s := by
    have he : M.center (M.accel (q s)) = 0 := by
      unfold Masses.center Masses.accel
      module
    rw [← he]
    exact center_speed M (h.force s)
  have hc := is_const_of_deriv_eq_zero (fun u => (center u).differentiableAt)
    (fun u => (center u).deriv) t 0
  have work (s) := Masses.rest_work (h.speed s) (h.force s) (h.apart s)
  have hw := is_const_of_deriv_eq_zero (fun u => (work u).differentiableAt)
    (fun u => (work u).deriv) t 0
  rw [Masses.energyOf,Masses.energyOf,spread_velocity,spread_velocity,hc]
  linarith only [hw]

lemma Whole.physical (h : Whole M q v) (t : ℝ) :
    Physical M (M.energyOf (q 0) (v 0)) q t := by
  have hd : deriv q = v := funext fun x => (h.speed x).deriv
  have ho := (ordinary_edges _).mp (h.apart t)
  refine ⟨spread_pos M (h.apart t),(h.speed t).continuousAt,
    (center_speed M (h.speed t)).differentiableAt,?_,?_,?_,?_⟩
  · intro _
    rw [hd]
    exact ⟨h.energy t,(h.speed t).differentiableAt,h.force t⟩
  · exact fun e => (ho.1 (sub_eq_zero.mpr e.symm)).elim
  · exact fun e => (ho.2.1 (sub_eq_zero.mpr e.symm)).elim
  · exact fun e => (ho.2.2 (sub_eq_zero.mpr e.symm)).elim

lemma Whole.same_near (h : Whole M q v) (k : Flight M e D g) (ht : t ∈ D)
    (hp : q t = g t) (hv : v t = deriv g t) : q =ᶠ[𝓝 t] g := by
  let x := fun u => (q u,v u)
  let y := fun u => (g u,deriv g u)
  have match_at : x t = y t := Prod.ext hp hv
  have ordinary := (show Sundman.ordinary (g t) from hp ▸ h.apart t)
  have dx (u : ℝ) : HasDerivAt x (field M (x u)) u := (h.speed u).prodMk (h.force u)
  have dy : ∀ᶠ u in 𝓝 t, HasDerivAt y (field M (y u)) u := by
    filter_upwards [k.near ht,Signal.regular_near (k.laws t ht) ordinary] with u hu ho
    obtain ⟨_,hq,ha⟩ := hu.regular ho
    exact hq.hasDerivAt.prodMk ha
  obtain ⟨K,U,hu,hK⟩ := (field_regular (V := v t) M (h.apart t)).exists_lipschitzOnWith
  have hy : U ∈ 𝓝 (y t) := match_at ▸ hu
  have eq : x =ᶠ[𝓝 t] y := ODE_solution_unique_of_eventually
    (v := fun _ => field M) (s := fun _ => U) (Eventually.of_forall fun _ => hK)
    (eventually_of_mem ((dx t).continuousAt hu) fun u i => ⟨dx u,i⟩)
    (dy.and (dy.self_of_nhds.continuousAt hy)) match_at
  exact eq.mono fun _ he => congrArg Prod.fst he

private lemma limiting {u w : ℝ → Triple3} (hu : ContinuousAt u t) (hw : ContinuousAt w t)
    (h : ∃ᶠ s in 𝓝 t, u s = w s) : u t = w t := by
  apply sub_eq_zero.mp
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (h.mono fun _ he => sub_eq_zero.mpr he) (hu.sub hw)

lemma Whole.agrees (h : Whole M q v) (k : Flight M e D g)
    (hp : q 0 = g 0) (hv : v 0 = deriv g 0) : EqOn q g D := by
  let A := {t | q =ᶠ[𝓝 t] g}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun t he => eventually_eventually_nhds.mpr he
  have step : closure A ∩ D ⊆ A := by
    rintro t ⟨hc,ht⟩
    have near : ∃ᶠ s in 𝓝 t, q =ᶠ[𝓝 s] g := mem_closure_iff_frequently.mp hc
    have eq := limiting (h.speed t).continuousAt (k.laws t ht).cont
      (near.mono fun _ he => he.self_of_nhds)
    have ha := ((k.laws t ht).regular (eq ▸ h.apart t)).2.2
    exact h.same_near k ht eq (limiting (h.force t).continuousAt ha.continuousAt
      (near.mono fun s he => (h.speed s).deriv.symm.trans he.deriv.self_of_nhds))
  have here : D ⊆ A := k.interval.subset_of_closure_inter_subset ho
    ⟨0,k.origin,h.same_near k k.origin hp hv⟩ step
  exact fun _ ht => (show q =ᶠ[𝓝 _] g from here ht).self_of_nhds

theorem Whole.maximal (h : Whole M q v) : MaximalFlight M (q 0) (v 0) univ q := by
  refine ⟨⟨isOpen_univ,isPreconnected_univ,mem_univ _,fun t _ => h.physical t⟩,rfl,
    h.speed 0,?_,⟨fun k => (not_bddAbove_univ k).elim,fun k => (not_bddBelow_univ k).elim⟩,
    fun _ _ _ => rfl,?_⟩
  · intro a _ b _
    simp [h.apart]
  · intro e D g k hg hv
    exact ⟨subset_univ _,h.agrees k hg.symm hv.deriv.symm⟩

theorem Swift.motion (h : Swift M d P V) :
    ∃ q, MaximalFlight M P V univ q ∧ ∀ t, d*(1+|t|) < gap (q t) := by
  obtain ⟨z,hz,r⟩ := h.whole
  have H : Whole M (fun t => (z t).1) (fun t => (z t).2) :=
    ⟨fun t => (positive _).mp ((mul_pos h.pos (by positivity)).trans (r t).1),
      fun t => (r t).2.fst,fun t => (r t).2.snd⟩
  exact ⟨_,by simpa only [hz] using H.maximal,fun t => (r t).1⟩

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## Moving along an affine line of velocities

If the direction leaves the three radial rates unchanged and has nonzero
relative velocities on every edge, the large parameters give complete
motions. For a collinear release one transverse vector suffices.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides.Scatter
open Turn (rates Feasible Rates)

variable {M : Masses} {P V W R : Triple3} {X U Z : E} {d : ℝ} {r : Rates}

lemma far (U : E) (hz : Z ≠ 0) : Tendsto (fun s : ℝ => ‖U+s • Z‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hp := norm_pos_iff.mpr hz
  filter_upwards [eventually_ge_atTop ((B+‖U‖)/‖Z‖)] with s hs
  have ha := (div_le_iff₀ hp).mp hs
  have h := norm_sub_norm_le (s • Z) (-U)
  rw [norm_neg,sub_neg_eq_add,add_comm (s • Z),norm_smul,Real.norm_eq_abs] at h
  linarith only [ha,h,mul_le_mul_of_nonneg_right (le_abs_self s) hp.le]

lemma fast (M : Masses) (U : E) (hx : 2*d < ‖X‖) (hz : Z ≠ 0) (ht : ⟪X,Z⟫ = 0) :
    ∀ᶠ s : ℝ in atTop, Fast M d X (U+s • Z) := by
  filter_upwards [(far U hz).eventually
    (eventually_ge_atTop (2*(d+2*cost M d)^2+(⟪X,U⟫/d)^2+1))] with s hs
  refine ⟨hx,?_⟩
  rw [inner_add_right,real_inner_smul_right,ht,mul_zero,add_zero]
  nlinarith only [hs,sq_nonneg (‖U+s • Z‖-1/2)]

lemma edges (V R : Triple3) (s : ℝ) :
    a (V+s • R) = a V+s • a R ∧ b (V+s • R) = b V+s • b R ∧
    c (V+s • R) = c V+s • c R := by
  simp only [a,b,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  exact ⟨by module,by module,by module⟩

lemma same_rates (V : Triple3) (h : rates P R = 0) (s : ℝ) :
    rates P (V+s • R) = rates P V := by
  obtain ⟨x,y,z⟩ := edges V R s
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  simp only [rates,x,y,z,inner_add_right,real_inner_smul_right,h.1,h.2.1,h.2.2,mul_zero,add_zero]

lemma growing (M : Masses) (V : Triple3) (hd : 0 < d) (hp : 2*d < gap P)
    (hr : Sundman.ordinary R) (h : rates P R = 0) :
    ∀ᶠ s : ℝ in atTop, Swift M d P (V+s • R) := by
  simp only [gap,lt_min_iff] at hp
  rw [ordinary_edges] at hr
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  filter_upwards [fast M (a V) hp.1 hr.1 h.1,fast M (b V) hp.2.1 hr.2.1 h.2.1,
    fast M (c V) hp.2.2 hr.2.2 h.2.2] with s x y z
  obtain ⟨e,f,g⟩ := edges V R s
  exact ⟨hd,e.symm ▸ x,f.symm ▸ y,g.symm ▸ z⟩

lemma flat (M : Masses) (hd : 0 < d) (hp : 2*d < gap P) (hc : Collinear P)
    (hr : Feasible P r) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V ≠ rows P W := by
  have ho := (positive P).mp (by linarith only [hd,hp])
  obtain ⟨V,_,hv,_⟩ := Turn.along_line ho hc hr
  obtain ⟨z,hz,k⟩ := Turn.off_axis ho
  have hn := real_inner_self_pos.mp k
  let R := Turn.pack z z
  have h : rates P R = 0 := by
    obtain ⟨t,ht⟩ := hc
    simp only [R,rates,Turn.first,Turn.second,Congruence.last,ht,
      inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
      hz,mul_zero,add_zero,neg_zero]
    rfl
  have r₀ : Sundman.ordinary R := by
    rw [ordinary_edges]
    change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
    simp only [R,Turn.first,Turn.second,Turn.third,neg_ne_zero,← two_smul ℝ]
    exact ⟨hn,hn,smul_ne_zero (by norm_num) hn⟩
  have good := growing M V hd hp r₀ h
  obtain ⟨s,hs⟩ := good.exists
  obtain ⟨t,ht,lt⟩ := (good.and ((far (a V) hn).eventually
    (eventually_gt_atTop ‖a (V+s • R)‖))).exists
  refine ⟨_,_,hs,ht,(same_rates V h s).trans hv,(same_rates V h t).trans hv,?_⟩
  intro eq
  have he := congrArg (fun a => a.1.2.2) eq
  change ⟪a (V+s • R),a (V+s • R)⟫ = ⟪a (V+t • R),a (V+t • R)⟫ at he
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,(edges V R t).1] at he
  exact (pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)).ne
    (by simpa only [R,Turn.first] using he)

end ThreeBody.Space.Sides.Scatter
end
end

/-!
## Amplifying an ambiguity

Let V and W have the same radial products and squared speeds on all
three edges, but different alternating products. Move the two velocities
out from their midpoint by the same factor. Each squared speed acquires
the same increment on the two sides of the comparison. The increment
is s(1+s) times the squared difference of the original edge velocities.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides.Scatter
open Turn (rates Rates)

variable {P V W R : Triple3} {d : ℝ}

lemma sub_edges (V W : Triple3) :
    a (V-W) = a V - a W ∧ b (V-W) = b V - b W ∧ c (V-W) = c V - c W := by
  simp only [a,b,c,Prod.fst_sub,Prod.snd_sub]
  exact ⟨by module,by module,by module⟩

lemma zero_rates (h : rows P V = rows P W) : rates P (V-W) = 0 := by
  obtain ⟨x,y,z⟩ := sub_edges V W
  simp only [rows,data,Prod.mk.injEq] at h
  rw [rates,x,y,z,inner_sub_right,inner_sub_right,inner_sub_right,
    h.1.2.1,h.2.1.2.1,h.2.2.2.1,sub_self,sub_self,sub_self]
  rfl

lemma distinct (hz : rates P R = 0) (hj : skew P R ≠ 0) : Sundman.ordinary R := by
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at hz
  obtain ⟨x,y,z⟩ := hz
  rw [Congruence.last P,Congruence.last R,inner_neg_left,inner_neg_right,
    neg_neg,inner_add_left,inner_add_right,inner_add_right,x,y] at z
  rw [skew,real_inner_comm (b P) (a R)] at hj
  rw [ordinary_edges]
  change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
  refine ⟨fun he => hj ?_,fun he => hj ?_,fun he => hj ?_⟩
  · rw [he,inner_zero_right] at z ⊢
    linarith
  · rw [he,inner_zero_right] at z ⊢
    linarith
  · rw [Congruence.last,neg_eq_zero] at he
    have e := congrArg (fun u => ⟪a P,u⟫) he
    simp only [inner_add_right,inner_zero_right,x] at e
    linarith

lemma skew_sub (P V W : Triple3) : skew P (V-W) = skew P V-skew P W := by
  simp only [skew,(sub_edges V W).1,(sub_edges V W).2.1,inner_sub_left,inner_sub_right]
  ring

lemma skew_add (P V R : Triple3) (s : ℝ) :
    skew P (V+s • R) = skew P V+s*skew P R := by
  simp only [skew,(edges V R s).1,(edges V R s).2.1,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

def mark (s : ℝ) (R : E) (x : ℝ × ℝ × ℝ) :=
  (x.1,x.2.1,x.2.2+s*(1+s)*⟪R,R⟫)

lemma update {X V W : E} (h : data X V = data X W) (s : ℝ) :
    data X (V+s • (V-W)) = mark s (V-W) (data X V) := by
  simp only [data,Prod.mk.injEq] at h
  simp only [data,mark,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,real_inner_comm W V,h.2.1,h.2.2,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring⟩

lemma marked (h : rows P V = rows P W) (s : ℝ) :
    rows P (V+s • (V-W)) =
      (mark s (a V-a W) (rows P V).1,mark s (b V-b W) (rows P V).2.1,
       mark s (c V-c W) (rows P V).2.2) := by
  obtain ⟨x,y,z⟩ := sub_edges V W
  obtain ⟨i,j,k⟩ := edges V (V-W) s
  simp only [rows,Prod.mk.injEq] at h
  simp only [rows,i,j,k,x,y,z,update h.1,update h.2.1,update h.2.2]

lemma both (h : rows P V = rows P W) (s : ℝ) :
    rows P (V+s • (V-W)) = rows P (W+s • (W-V)) := by
  rw [marked h,marked h.symm,h,← neg_sub (a V) (a W),← neg_sub (b V) (b W),
    ← neg_sub (c V) (c W)]
  simp only [mark,inner_neg_left,inner_neg_right,neg_neg]

lemma recover {x y : ℝ × ℝ × ℝ} {U Z : E} {s : ℝ} (hs : 0 ≤ s)
    (u : mark s U x = mark s Z y) (v : mark (s+1) U x = mark (s+1) Z y) : x = y := by
  simp only [mark,Prod.mk.injEq] at u v
  refine Prod.ext u.1 (Prod.ext u.2.1 (sub_eq_zero.mp ?_))
  apply (mul_eq_zero.mp (show (2*s+2)*(x.2.2-y.2.2) = 0 from ?_)).resolve_left (by linarith)
  linear_combination (s+1)*(s+2)*u.2.2 - s*(s+1)*v.2.2

lemma two_times (h : rows P V = rows P W) {s : ℝ} (hs : 0 ≤ s)
    (u : Uniform P (V+s • (V-W))) (v : Uniform P (V+(s+1) • (V-W))) : Uniform P V := by
  rw [Uniform,marked h] at u v
  exact ⟨recover hs u.1 v.1,recover hs u.2 v.2⟩

theorem triangular (M : Masses) (hd : 0 < d) (hp : 2*d < gap P) (hn : ¬Collinear P)
    (r : Rates) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V = rows P W ∧ skew P V ≠ skew P W ∧ ¬Uniform P V := by
  have ho := (positive P).mp (by linarith only [hd,hp])
  obtain ⟨V,W,hv,hw,eq,j,u⟩ := Turn.alternatives ho hn r
  have forward := growing M V hd hp
    (distinct (zero_rates eq) (by rw [skew_sub];exact sub_ne_zero.mpr j)) (zero_rates eq)
  have reverse := growing M W hd hp
    (distinct (zero_rates eq.symm) (by rw [skew_sub];exact sub_ne_zero.mpr j.symm)) (zero_rates eq.symm)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((forward.and reverse).and (eventually_ge_atTop 0))
  have pick : ∃ s : ℝ, B ≤ s ∧ ¬Uniform P (V+s • (V-W)) := by
    by_contra! all
    exact u (two_times eq (hB B le_rfl).2 (all B le_rfl) (all (B+1) (by linarith)))
  obtain ⟨s,hs,hs'⟩ := pick
  obtain ⟨⟨hu,hv'⟩,hnn⟩ := hB s hs
  refine ⟨_,_,hu,hv',(same_rates V (zero_rates eq) s).trans hv,
    (same_rates W (zero_rates eq.symm) s).trans hw,both eq s,?_,hs'⟩
  rw [skew_add,skew_add,skew_sub,skew_sub]
  intro e
  have : (1+2*s)*(skew P V-skew P W) = 0 := by linear_combination e
  exact (mul_ne_zero (by linarith only [hnn]) (sub_ne_zero.mpr j)) this

end ThreeBody.Space.Sides.Scatter
end
end

/-! ## Sharpness among motions that stay separated for all time -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Sides.Scatter
open Turn (Rates Feasible)

variable (M : Masses) {P : Triple3} (hp : Sundman.ordinary P) {r : Rates}
include hp

/-- Fix the actual positions, the three feasible radial rates and any
d below half the original minimum distance. Even within motions whose
three distances exceed d(1+|t|) at every real t, one fewer derivative
does not suffice to recover the three distance functions. -/
theorem separated (hr : Feasible P r) {d : ℝ} (hd : 0 < d) (hi : 2*d < gap P) :
    ∃ V W f g, MaximalFlight M P V univ f ∧ MaximalFlight M P W univ g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      (∀ t, d*(1+|t|) < gap (f t)) ∧ (∀ t, d*(1+|t|) < gap (g t)) ∧
      Observations (order P r - 1) f g ∧ ¬ History univ univ f g := by
  by_cases hc : Collinear P
  · obtain ⟨V,W,h,k,v,w,e⟩ := flat M hd hi hc hr
    obtain ⟨f,H,hf⟩ := h.motion
    obtain ⟨g,K,hg⟩ := k.motion
    refine ⟨V,W,f,g,H,K,v,w,hf,hg,?_,fun a => e ((inputs H K hp hp).mpr a).1⟩
    rw [order,ite_eq_left hc]
    exact same_first H K hp (v.trans w.symm)
  obtain ⟨V,W,h,k,v,w,e,j,u⟩ := triangular M hd hi hc r
  obtain ⟨f,H,hf⟩ := h.motion
  obtain ⟨g,K,hg⟩ := k.motion
  refine ⟨V,W,f,g,H,K,v,w,hf,hg,?_,?_⟩
  · rw [←v]
    exact until_last hc H K hp e
  exact fun a => ((inputs H K hp hp).mpr a).2.elim j u

theorem rivals (hr : Feasible P r) :
    ∃ V W D F f g, MaximalFlight M P V D f ∧ MaximalFlight M P W F g ∧
      Turn.rates P V = r ∧ Turn.rates P W = r ∧
      Observations (order P r - 1) f g ∧ ¬ History D F f g := by
  have h := (positive _).mpr hp
  obtain ⟨V,W,f,g,H,K,v,w,_,_,eq,ne⟩ :=
    separated M hp hr (d := gap P/3) (by linarith) (by linarith)
  exact ⟨V,W,univ,univ,f,g,H,K,v,w,eq,ne⟩

theorem possible : (∃ V D f, MaximalFlight M P V D f ∧ Turn.rates P V = r) ↔ Feasible P r := by
  constructor
  · rintro ⟨V,_,_,_,rfl⟩
    exact Turn.necessary P V
  intro hr
  obtain ⟨V,_,D,_,f,_,H,_,v,_⟩ := rivals M hp hr
  exact ⟨V,D,f,H,v⟩

theorem minimum (hr : Feasible P r) :
    IsLeast {n | Determines M P r n} (order P r) := by
  constructor
  · intro V Q W D F f g H K hq h
    rw [←h]
    exact (enough H K hp hq).mp
  intro n (hn : Determines M P r n)
  obtain ⟨_,_,_,_,_,_,H,K,v,_,eq,miss⟩ := rivals M hp hr
  by_contra! e
  exact miss (hn H K hp v fun i hi => eq i (by omega))

end ThreeBody.Space.Sides.Scatter
end
end
