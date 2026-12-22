module

public import Triples

/-!
## A comparison of second derivatives at infinity

The first derivative of inertia is continuous even at a binary.
In the curvature test it is enough to know the second derivative
immediately to the right of every sufficiently late date.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail

abbrev Scalar := ℝ → ℝ

variable {f v : Scalar} {a b : ℝ}

/-- A fresh strictly increasing right interval at each point rules out
a maximum before the right endpoint. -/
lemma rising_right (h : ∀ᶠ t in atTop, ContinuousAt f t ∧
    ∀ᶠ u in 𝓝[>] t, ∃ w > 0, HasDerivAt f w u) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f t ≤ f u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T] with t ht
  intro u hu
  have hc : ContinuousOn f (Icc t u) := fun x hx =>
    (hT x (ht.trans hx.1)).1.continuousWithinAt
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn ⟨t,left_mem_Icc.mpr hu⟩ hc
  suffices x = u by subst x; exact m (left_mem_Icc.mpr hu)
  by_contra ne
  obtain ⟨z,hz,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hT x (ht.trans hx.1)).2.and ((gt_mem_nhds (hx.2.lt_of_ne ne)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨y,hy,hyz⟩ := exists_between (show x < z from hz)
  have yu : y < u := (hd ⟨hy,hyz⟩).2
  have hm : StrictMonoOn f (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc hx.1 yu.le))
    rw [interior_Icc]
    intro s hs
    obtain ⟨w,hw,hf⟩ := (hd (show s ∈ Ioo x z from ⟨hs.1,hs.2.trans hyz⟩)).1
    rwa [hf.deriv]
  exact (hm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy).not_ge
    (m (show y ∈ Icc t u from ⟨hx.1.trans hy.le,yu.le⟩))

lemma rising (h : ∀ᶠ t in atTop, ∃ w > 0, HasDerivAt f w t) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f t ≤ f u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  apply rising_right
  filter_upwards [eventually_gt_atTop T] with t ht
  obtain ⟨_,_,hf⟩ := hT t ht.le
  refine ⟨hf.continuousAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hT s (ht.trans (show t < s from hs)).le

lemma lower (h : ∀ᶠ t in atTop, ∃ w > a, HasDerivAt f w t) :
    ∃ c, ∀ᶠ t in atTop, a*t+c ≤ f t := by
  have m : ∀ᶠ t in atTop, ∀ u ≥ t, f t-a*t ≤ f u-a*u := by
    apply rising (f := fun t => f t-a*t)
    filter_upwards [h] with t ht
    obtain ⟨w,hw,hf⟩ := ht
    exact ⟨_,sub_pos.mpr hw,by simpa using hf.fun_sub ((hasDerivAt_id' t).const_mul a)⟩
  obtain ⟨t,ht⟩ := m.exists
  refine ⟨f t-a*t,?_⟩
  filter_upwards [eventually_ge_atTop t] with u hu
  linarith only [ht u hu]

lemma divide_lower (h : ∀ᶠ t in atTop, ∃ w > b, HasDerivAt f w t) (hab : a < b) :
    ∀ᶠ t in atTop, a < f t/t := by
  obtain ⟨c,hc⟩ := lower h
  have lim : Tendsto (fun t => b+c/t) atTop (𝓝 b) := by
    simpa using ((show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_div_atTop c).const_add b
  filter_upwards [hc,lim.eventually (lt_mem_nhds hab),eventually_gt_atTop 0] with t ht w hp
  exact w.trans_le (by field_simp; linarith)

lemma slope (hd : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun t => f t/t) atTop (𝓝 a) := by
  have low {g p : Scalar} {x y : ℝ} (d : ∀ᶠ t in atTop, HasDerivAt g (p t) t)
      (l : Tendsto p atTop (𝓝 x)) (hy : y < x) : ∀ᶠ t in atTop, y < g t/t := by
    obtain ⟨k,hk,hx⟩ := exists_between hy
    exact divide_lower ((d.and (l.eventually (lt_mem_nhds hx))).mono
      fun _ h => ⟨_,h.2,h.1⟩) hk
  refine tendsto_order.mpr ⟨fun _ => low hd hv,fun b hb => ?_⟩
  simpa only [neg_div,neg_lt_neg_iff] using
    (low (g := fun t => -f t) (p := fun t => -v t) (hd.mono fun _ d => d.neg)
      hv.neg (neg_lt_neg hb))

/-- An eventually bounded above function cannot have second derivative
strictly greater than a positive multiple of 1/t off isolated dates. -/
theorem curvature (ha : 0 < a) (bound : ∀ᶠ t in atTop, f t ≤ b)
    (h : ∀ᶠ t in atTop, HasDerivAt f (v t) t ∧ ContinuousAt v t ∧
       ∀ᶠ s in 𝓝[>] t, ∃ w, a/s < w ∧ HasDerivAt v w s) : False := by
  have grow : ∀ᶠ t in atTop, ∀ u ≥ t, v t - a*Real.log t ≤ v u - a*Real.log u := by
    apply rising_right (f := fun x => v x - a*Real.log x)
    filter_upwards [h,eventually_gt_atTop 0] with t ht hp
    refine ⟨ht.2.1.sub (continuousAt_const.mul (Real.continuousAt_log hp.ne')),?_⟩
    filter_upwards [ht.2.2,self_mem_nhdsWithin] with s hs hts
    obtain ⟨w,hw,d⟩ := hs
    refine ⟨w-a/s,sub_pos.mpr hw,?_⟩
    simpa only [div_eq_mul_inv] using d.fun_sub
      ((Real.hasDerivAt_log (hp.trans (show t < s from hts)).ne').const_mul a)
  obtain ⟨t,ht⟩ := grow.exists
  have high : ∀ᶠ u in atTop, ∃ w > 1, HasDerivAt f w u := by
    have step := Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop ((1-(v t - a*Real.log t))/a))
    filter_upwards [eventually_ge_atTop t,step,h] with u hu w hh
    exact ⟨_,by linarith only [ht _ hu,(div_lt_iff₀ ha).mp w],hh.1⟩
  obtain ⟨c,hc⟩ := lower high
  obtain ⟨s,⟨hs,hb⟩,hw⟩ := ((hc.and bound).and (eventually_gt_atTop (b-c))).exists
  linarith

end ThreeBody.Space.Tail
end
end

/-! ## A radial comparison with no expansion of the position -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail
variable {r v w : Scalar} {k : ℝ}

lemma decreasing_limit (h : ∀ᶠ t in atTop, ∀ u ≥ t, v u ≤ v t)
    (b : ∀ᶠ t in atTop, k ≤ v t) :
    ∃ a, k ≤ a ∧ Tendsto v atTop (𝓝 a) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and b)
  let z : ℝ → ℝ := fun t => v (max T t)
  have anti : Antitone z := fun _ _ hxy => (hT _ (le_max_left _ _)).1 _ (max_le_max_left _ hxy)
  have hb : BddBelow (range z) := by
    refine ⟨k,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (hT _ (le_max_left _ _)).2
  have l : Tendsto v atTop (𝓝 (⨅ t, z t)) :=
    (tendsto_atTop_ciInf anti hb).congr' ((eventually_ge_atTop T).mono
      fun t ht => show v (max T t) = v t by rw [max_eq_right ht])
  exact ⟨_,ge_of_tendsto l b,l⟩

lemma decreasing {f : Scalar} (h : ∀ᶠ t in atTop, ∃ w < 0, HasDerivAt f w t) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f u ≤ f t := by
  have k : ∀ᶠ t in atTop, ∃ d > 0, HasDerivAt (fun x => -f x) d t := by
    filter_upwards [h] with t ht
    obtain ⟨w,hw,hf⟩ := ht
    exact ⟨-w,neg_pos.mpr hw,hf.neg⟩
  simpa only [neg_le_neg_iff] using rising k

/-- An unbounded radius with eventually negative second derivative has
a nonnegative limiting speed. The coefficient of 1/r in the squared speed
then follows by applying l'Hôpital once, before integrating in time. -/
theorem radial (hk : 0 < k) (hr : Tendsto r atTop atTop)
    (hd : ∀ᶠ t in atTop, HasDerivAt r (v t) t)
    (he : ∀ᶠ t in atTop, HasDerivAt v (w t) t)
    (hl : Tendsto (fun t => r t ^ 2*w t) atTop (𝓝 (-k))) :
    ∃ a, 0 ≤ a ∧ Tendsto v atTop (𝓝 a) ∧
      Tendsto (fun t => r t*(v t ^ 2-a^2)) atTop (𝓝 (2*k)) := by
  have pos := hr.eventually (eventually_gt_atTop 0)
  have neg : ∀ᶠ t in atTop, w t < 0 := by
    filter_upwards [hl.eventually (gt_mem_nhds (neg_neg_of_pos hk)),pos] with t ht h
    exact neg_of_mul_neg_right ht (sq_nonneg _)
  have down := decreasing ((neg.and he).mono fun t h => ⟨w t,h.1,h.2⟩)
  have plus : ∀ᶠ t in atTop, 0 < v t := by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (he.and neg)
    filter_upwards [eventually_ge_atTop T] with t hTt
    by_contra! hn
    have m : StrictAntiOn v (Ici T) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
      · exact fun x hx => (hT x hx).1.continuousAt.continuousWithinAt
      intro x hx
      obtain ⟨hx,hneg⟩ := hT x (interior_subset hx)
      rwa [hx.deriv]
    have dn : ∀ᶠ u in atTop, ∃ z < 0, HasDerivAt r z u := by
      filter_upwards [hd,eventually_gt_atTop t] with u hu w
      exact ⟨_,(m hTt (hTt.trans w.le) w).trans_le hn,hu⟩
    obtain ⟨s,hs⟩ := (decreasing dn).exists
    obtain ⟨u,hu,hg⟩ := ((eventually_ge_atTop s).and (hr.eventually (eventually_gt_atTop (r s)))).exists
    exact hg.not_ge (hs u hu)
  obtain ⟨a,ha,limit⟩ := decreasing_limit down (plus.mono fun _ hp => hp.le)
  refine ⟨a,ha,limit,?_⟩
  have top : ∀ᶠ t in atTop, HasDerivAt (fun x => v x^2-a^2) (2*v t*w t) t := by
    filter_upwards [he] with t ht
    simpa using (ht.pow 2).sub_const (a^2)
  have bot : ∀ᶠ t in atTop, HasDerivAt (fun x => (r x)⁻¹) (-v t/r t^2) t :=
    (hd.and pos).mono fun _ h => h.1.inv h.2.ne'
  have nz : ∀ᶠ t in atTop, -v t/r t^2 ≠ 0 :=
    (plus.and pos).mono fun _ h => div_ne_zero (neg_ne_zero.mpr h.1.ne') (pow_ne_zero _ h.2.ne')
  have num : Tendsto (fun x => v x^2-a^2) atTop (𝓝 0) := by
    convert! (limit.pow 2).sub_const (a^2) using 2
    ring
  have ratio : Tendsto (fun t => (2*v t*w t)/(-v t/r t^2)) atTop (𝓝 (2*k)) := by
    have l : Tendsto (fun t => -2*(r t^2*w t)) atTop (𝓝 (2*k)) := by
      convert! hl.const_mul (-2) using 2
      ring
    apply l.congr'
    filter_upwards [pos,plus] with t ht hv
    field_simp
  apply (HasDerivAt.lhopital_zero_atTop top bot nz num
    (tendsto_inv_atTop_zero.comp hr) ratio).congr'
  exact Eventually.of_forall fun t => by simp only [div_inv_eq_mul,mul_comm]

end ThreeBody.Space.Tail
end
end

/-!
## The exterior angular momentum

In the Jacobi frame, r is the length of the selected pair and ρ the
distance to its centre. The limiting direction at a contact is local.
The angular momentum itself is independent of that direction.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path

variable {P : Path} {t : ℝ} (i j : Fin 3)

def Around (P : Path) (t : ℝ) := ∃ d, ({P with D := d} : Path).Through t

lemma Around.w (h : P.Around t) : HasDerivAt P.w (P.Q t) t := by
  obtain ⟨_,h⟩ := h
  exact Clock.removable h.w h.Q (h.near.mono fun _ o => o.outer)

lemma Around.y (h : P.Around t) : HasDerivAt P.Y (P.w t) t := by
  obtain ⟨_,h⟩ := h
  exact h.y.hasDerivAt

lemma ν_pos (P : Path) : 0 < P.ν :=
  div_pos (mul_pos P.M.h₁ P.pair_pos) P.M.total_pos

def turn (x v : E) := x i*v j-x j*v i

lemma turn_rate {f g : Vector} {u v : E} (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => turn i j (f s) (g s)) (turn i j u (g t)+turn i j (f t) v) t := by
  convert! (((project hf i).mul (project hg j)).sub ((project hf j).mul (project hg i))) using 1
  unfold turn
  ring

def spin (P : Path) (t : ℝ) :=
  P.μ * turn i j (P.X t) (P.v t) + P.ν * turn i j (P.Y t) (P.w t)

lemma Ordinary.spin (o : P.Ordinary t) : HasDerivAt (P.spin i j) 0 t := by
  have d := ((turn_rate i j o.x o.inner).const_mul P.μ).add
    ((turn_rate i j o.y o.outer).const_mul P.ν)
  convert! d using 1
  simp only [F,Q,R,S,turn,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  have h₁ := P.M.total_pos
  have h₂ := P.pair_pos
  unfold μ ν b c
  field_simp
  ring

lemma Through.spin (h : P.Through t) : ContinuousAt (P.spin i j) t := by
  have e : (fun s => turn i j (P.X s) (P.v s)) =
      fun s => turn i j (P.axis s) (P.p s) := by
    funext s
    by_cases z : P.X s = 0
    · simp [turn,Path.p,Path.r,z]
    have hp := norm_ne_zero_iff.mpr z
    simp only [Path.axis,ite_eq_right z,unitEdge,turn,Path.p,Path.r,PiLp.smul_apply,smul_eq_mul]
    field_simp
  have w {f g : Vector} (u : ContinuousAt f t) (v : ContinuousAt g t) :
      ContinuousAt (fun s => turn i j (f s) (g s)) t :=
    ((at_coord u i).mul (at_coord v j)).sub ((at_coord u j).mul (at_coord v i))
  exact (continuousAt_const.mul (e.symm ▸ w h.axis h.p)).add
    (continuousAt_const.mul (w h.y.continuousAt h.w))

lemma Around.spin (h : P.Around t) : HasDerivAt (P.spin i j) 0 t := by
  obtain ⟨_,h⟩ := h
  exact Clock.removable (h.spin i j) continuousAt_const (h.near.mono fun _ o => o.spin i j)

lemma conserved (h : ∀ᶠ u in atTop, P.Around u) :
    ∃ L, ∀ᶠ u in atTop, P.spin i j u = L := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have k : ∀ u ∈ Ioi T, HasDerivAt (P.spin i j) 0 u :=
    fun s hs => (hT s (le_of_lt hs)).spin i j
  have p : T+1 ∈ Ioi T := by simp
  exact ⟨_,(eventually_gt_atTop T).mono fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun a ha => (k a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (k a ha).deriv) hs p⟩

lemma turns (x v : E) :
    turn 0 1 x v ^ 2 + turn 1 2 x v ^ 2 + turn 2 0 x v ^ 2 =
      ‖x‖^2 * ‖v‖^2-⟪x,v⟫^2 := by
  rw [norm3,norm3,dot3]
  unfold turn
  ring

end ThreeBody.Space.Binary.Path
end
end

/-! ## A bounded pair and a receding spectator -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Tail
variable {f g : Scalar} {a b : ℝ}

lemma negligible (hg : Tendsto g atTop atTop) (hb : ∀ᶠ t in atTop, |f t| ≤ b) :
    Tendsto (fun t => f t/g t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (hg.const_div_atTop b)
  filter_upwards [hg.eventually (eventually_gt_atTop 0),hb] with t ht h
  rwa [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_div_iff_of_pos_right ht]

lemma shifts (hg : Tendsto g atTop atTop) (hb : ∀ᶠ t in atTop, |f t-g t| ≤ b) :
    Tendsto (fun t => f t/g t) atTop (𝓝 1) := by
  have h := (negligible (f := fun t => f t-g t) hg hb).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  rw [sub_div,div_self ht.ne',sub_add_cancel]

lemma comparable (hg : Tendsto g atTop atTop) (ha : 0 < a)
    (h : Tendsto (fun t => f t/g t) atTop (𝓝 a)) : Tendsto f atTop atTop := by
  apply (h.pos_mul_atTop ha hg).congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

end ThreeBody.Space.Tail

namespace ThreeBody.Space.Binary.Path
open Tail
variable {P : Path} {t : ℝ}

def ρ (P : Path) (t : ℝ) := ‖P.Y t‖
def size (P : Path) (t : ℝ) := Real.sqrt (P.I t)
def κ (P : Path) := P.M.G * P.M.total
lemma κ_pos (P : Path) : 0 < P.κ := mul_pos P.M.grav P.M.total_pos

def sweep (P : Path) (t : ℝ) :=
  P.ρ t ^ 2 * ‖P.w t‖^2 - ⟪P.Y t,P.w t⟫^2

structure Close (P : Path) : Prop where
  laws : ∀ᶠ t in atTop, P.Around t
  tight : ∃ b > 0, ∀ᶠ t in atTop, P.r t ≤ b
  far : Tendsto P.ρ atTop atTop

lemma Close.pos (h : P.Close) : ∀ᶠ t in atTop, 0 < P.ρ t :=
  h.far.eventually (eventually_gt_atTop 0)

lemma Close.inner (h : P.Close) :
    Tendsto (fun t => P.r t/P.ρ t) atTop (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := h.tight
  exact negligible h.far (b := b) (by simpa only [r,abs_norm] using hb)

lemma Close.shift (h : P.Close) (a : ℝ) :
    Tendsto (fun t => ‖P.Y t+a • P.X t‖ / P.ρ t) atTop (𝓝 1) := by
  obtain ⟨b,_,hb⟩ := h.tight
  apply shifts h.far (b := ‖a‖*b)
  filter_upwards [hb] with t ht
  refine (abs_norm_sub_norm_le _ (P.Y t)).trans ?_
  rw [add_sub_cancel_left,norm_smul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma Close.left (h : P.Close) :
    Tendsto (fun t => P.ρ t * P.u t) atTop (𝓝 1) := by
  have y := (h.shift P.c).inv₀ one_ne_zero
  simp only [inv_div,inv_one] at y
  simpa only [Path.u,R,div_eq_mul_inv] using y

lemma Close.right (h : P.Close) :
    Tendsto (fun t => P.ρ t * P.z t) atTop (𝓝 1) := by
  have q : Tendsto (fun t => ‖P.S t‖ / P.ρ t) atTop (𝓝 1) := by
    simpa only [S,neg_smul,sub_eq_add_neg] using h.shift (-P.b)
  have y := q.inv₀ one_ne_zero
  simp only [inv_div,inv_one] at y
  simpa only [Path.z,div_eq_mul_inv] using y

lemma Close.distant (h : P.Close) :
    Tendsto P.U atTop (𝓝 0) := by
  have small {g : Tail.Scalar} (hg : Tendsto (fun t => P.ρ t*g t) atTop (𝓝 1)) :
      Tendsto g atTop (𝓝 0) := by
    apply (hg.div_atTop h.far).congr'
    filter_upwards [h.pos] with t ht
    exact mul_div_cancel_left₀ _ ht.ne'
  simpa only [Path.U,mul_zero,add_zero] using!
    (((small h.left).const_mul P.M.m₂).add ((small h.right).const_mul P.M.m₃)).const_mul
      (P.M.G*P.M.m₁)

lemma Close.scale (h : P.Close) :
    Tendsto (fun t => P.size t / P.ρ t) atTop (𝓝 (Real.sqrt P.ν)) := by
  have q := (((h.inner.pow 2).const_mul P.μ).add_const P.ν).sqrt
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at q
  apply q.congr'
  filter_upwards [h.pos] with t ht
  show Real.sqrt _ = Real.sqrt (P.μ*(P.r t)^2+P.ν*(P.ρ t)^2)/P.ρ t
  rw [show P.μ*(P.r t/P.ρ t)^2+P.ν = (P.μ*(P.r t)^2+P.ν*(P.ρ t)^2)/(P.ρ t)^2 by field_simp]
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq ht.le]

/-- The exterior acceleration has the monopole coefficient, even if
the bounded pair undergoes infinitely many collisions. -/
lemma Close.pull (h : P.Close) :
    Tendsto (fun t => P.ρ t*⟪P.Y t,P.Q t⟫) atTop (𝓝 (-P.κ)) := by
  have m : Tendsto (fun t => ⟪P.Y t,P.X t⟫ / P.ρ t^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h.inner
    filter_upwards [h.pos] with t ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht)]
    calc
      _ ≤ P.ρ t * P.r t / P.ρ t^2 :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
      _ = _ := by field_simp
  have left := ((h.left.pow 3).mul ((m.const_mul P.c).const_add 1)).const_mul P.b
  have right := ((h.right.pow 3).mul ((m.const_mul P.b).const_sub 1)).const_mul P.c
  have z := (left.add right).const_mul (-P.κ)
  have sum : P.b+P.c = 1 := by
    rw [b,c,← add_div]
    exact div_self P.pair_pos.ne'
  simp only [one_pow,mul_zero,add_zero,sub_zero,mul_one,sum] at z
  apply z.congr'
  filter_upwards [h.pos] with t ht
  simp only [Q,R,S,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,κ,neg_mul]
  rw [← show P.ρ t = ‖P.Y t‖ from rfl]
  field_simp

end ThreeBody.Space.Binary.Path
end
end

/-! ## Bounded internal motion contributes bounded angular momentum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path
variable {P : Path} {t : ℝ}

lemma Around.regular (h : P.Around t) (hx : P.X t ≠ 0) : P.Ordinary t := by
  obtain ⟨_,h⟩ := h
  have w := h.regular hx
  exact ⟨w.first,w.second,w.third,w.x,w.y,w.inner,w.outer,w.energy⟩

lemma Ordinary.kinetic (o : P.Ordinary t) :
    P.μ*‖P.v t‖^2 + P.ν*‖P.w t‖^2 =
      2 * (P.e + (P.μ*P.k*(P.r t)⁻¹ + P.U t)) := by
  rw [o.energy,h]
  have hm := P.μ_pos
  field_simp
  ring

lemma Close.internal (h : P.Close) :
    ∃ C, ∀ᶠ t in atTop, P.r t ^ 2 * ‖P.v t‖^2 ≤ C := by
  obtain ⟨b,hb,bound⟩ := h.tight
  have hm := P.μ_pos
  have hk := P.k_pos
  have hn := P.ν_pos
  refine ⟨(2*(|P.e|+1)*b^2 + 2*P.μ*P.k*b)/P.μ,?_⟩
  filter_upwards [bound,h.laws,h.distant.eventually (gt_mem_nhds zero_lt_one)] with t hr h₁ h₂
  have hz : 0 ≤ P.r t := norm_nonneg _
  rw [le_div_iff₀ hm]
  by_cases he : P.X t = 0
  · rw [show P.r t = 0 by simp [r,he],zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_mul]
    positivity
  have o := h₁.regular he
  calc
    _ ≤ P.r t ^ 2 * (P.μ*‖P.v t‖^2 + P.ν*‖P.w t‖^2) := by
      nlinarith only [mul_nonneg (sq_nonneg (P.r t)) (mul_nonneg hn.le (sq_nonneg ‖P.w t‖))]
    _ = 2*(P.e+P.U t)*P.r t^2 + 2*P.μ*P.k*P.r t := by
      rw [o.kinetic]
      have hp := o.pos
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul (by linarith only [h₂,le_abs_self P.e]) (pow_le_pow_left₀ hz hr 2)
          (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hr (by positivity)

lemma Close.radial_product (h : P.Close) : ∃ C, ∀ᶠ t in atTop, |P.H t| ≤ C := by
  obtain ⟨C,hC⟩ := h.internal
  refine ⟨Real.sqrt C,?_⟩
  filter_upwards [hC] with t ht
  refine (abs_real_inner_le_norm _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rwa [mul_pow]

lemma Close.tangential (h : P.Close) :
    ∃ C, ∀ᶠ t in atTop, |P.sweep t| ≤ C := by
  obtain ⟨C,hC⟩ := h.internal
  obtain ⟨a,h₀⟩ := conserved 0 1 h.laws
  obtain ⟨b,h₁⟩ := conserved 1 2 h.laws
  obtain ⟨c,h₂⟩ := conserved 2 0 h.laws
  refine ⟨(2*(a^2+b^2+c^2)+2*P.μ^2*C)/P.ν^2,?_⟩
  filter_upwards [hC,h₀,h₁,h₂] with t ht ha hb hc
  have each (i j : Fin 3) :
      P.ν^2 * turn i j (P.Y t) (P.w t)^2 ≤
      2*P.spin i j t ^ 2 + 2*P.μ^2 * turn i j (P.X t) (P.v t)^2 := by
    unfold spin
    linear_combination sq_nonneg
      (2*P.μ * turn i j (P.X t) (P.v t) + P.ν * turn i j (P.Y t) (P.w t))
  have hi := turns (P.X t) (P.v t)
  have ho : _ = P.sweep t := turns (P.Y t) (P.w t)
  have pos : 0 ≤ P.sweep t := by rw [←ho]; positivity
  rw [abs_of_nonneg pos,le_div_iff₀ (sq_pos_of_pos P.ν_pos),←ha,←hb,←hc]
  unfold r at ht
  linear_combination each 0 1 + each 1 2 + each 2 0 - P.ν^2*ho +
    2*P.μ^2*hi + 2*P.μ^2*ht + 2*P.μ^2*sq_nonneg ⟪P.X t,P.v t⟫

end ThreeBody.Space.Binary.Path
end
end

/-!
## Two coefficients suffice for bounded pairs

The exterior squared radius approximates inertia up to a bounded term.
Its second derivative, unlike that of inertia, is regular at all late dates.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail

structure Model (p : Scalar) (a b : ℝ) : Prop where
  grows : Tendsto (fun t => Real.sqrt (p t)) atTop atTop
  slope : Tendsto (fun t => Real.sqrt (p t)/t) atTop (𝓝 a)
  first : Tendsto (fun t => deriv p t / 2 / Real.sqrt (p t)) atTop (𝓝 a)
  outer : ∃ S V W : Scalar, ∃ C : ℝ,
    (∀ᶠ t in atTop, 0 ≤ p t-S t ∧ p t-S t ≤ C ∧ HasDerivAt S (2*V t) t ∧ HasDerivAt V (W t) t) ∧
    Tendsto (fun t => Real.sqrt (p t)*(W t-a^2)) atTop (𝓝 b)

end ThreeBody.Space.Tail

namespace ThreeBody.Space.Binary.Path
open Tail

def outward (P : Path) (t : ℝ) := ⟪P.Y t,P.w t⟫ / P.ρ t
def radialForce (P : Path) (t : ℝ) :=
  (P.sweep t / P.ρ t + P.ρ t * ⟪P.Y t,P.Q t⟫) / (P.ρ t)^2

variable {P : Path} {t : ℝ}

lemma Around.radius (h : P.Around t) (hr : 0 < P.ρ t) :
    HasDerivAt P.ρ (P.outward t) t := by
  simpa only [outward,ρ,div_eq_inv_mul] using!
    length_rate h.y (norm_pos_iff.mp hr)

lemma Around.speed (h : P.Around t) (hr : 0 < P.ρ t) :
    HasDerivAt P.outward (P.radialForce t) t := by
  convert! (h.y.inner ℝ h.w).div (h.radius hr) hr.ne' using 1
  rw [real_inner_self_eq_norm_sq]
  unfold radialForce sweep outward
  field_simp
  ring

lemma Close.radial (h : P.Close) :
    ∃ a, 0 ≤ a ∧ Tendsto P.outward atTop (𝓝 a) ∧
      Tendsto (fun t => P.ρ t*(P.outward t^2-a^2)) atTop (𝓝 (2*P.κ)) ∧
      Tendsto (fun t => P.ρ t^2 * P.radialForce t) atTop (𝓝 (-P.κ)) := by
  obtain ⟨C,hC⟩ := h.tangential
  have slope := (negligible h.far hC).add h.pull
  rw [zero_add] at slope
  have eq : Tendsto (fun t => P.ρ t^2 * P.radialForce t) atTop (𝓝 (-P.κ)) := by
    apply slope.congr'
    filter_upwards [h.pos] with t ht
    unfold radialForce
    field_simp
  obtain ⟨a,ha,lim,diff⟩ := Tail.radial P.κ_pos h.far
    ((h.laws.and h.pos).mono fun _ ht => ht.1.radius ht.2)
    ((h.laws.and h.pos).mono fun _ ht => ht.1.speed ht.2) eq
  exact ⟨a,ha,lim,diff,eq⟩

lemma Around.inertia (h : P.Around t) : HasDerivAt P.I (2*P.J t) t := by
  obtain ⟨_,h⟩ := h
  exact h.dI

lemma Close.first (h : P.Close) {a : ℝ} (ha : Tendsto P.outward atTop (𝓝 a)) :
    Tendsto (fun t => deriv P.I t / 2 / P.size t) atTop (𝓝 (Real.sqrt P.ν * a)) := by
  obtain ⟨C,hC⟩ := h.radial_product
  have hn := Real.sqrt_pos.mpr P.ν_pos
  have l := (((negligible h.far hC).const_mul P.μ).add (ha.const_mul P.ν)).div h.scale hn.ne'
  rw [mul_zero,zero_add,show P.ν*a/Real.sqrt P.ν=Real.sqrt P.ν*a by
    rw [div_eq_iff hn.ne',mul_right_comm,Real.mul_self_sqrt P.ν_pos.le]] at l
  apply l.congr'
  filter_upwards [h.pos,h.laws] with t ht w
  rw [w.inertia.deriv]
  unfold J outward
  rw [Pi.div_apply,div_div_eq_mul_div]
  congr 1
  field_simp

theorem Close.model (h : P.Close) :
    ∃ a, Model P.I a (P.κ * P.ν * Real.sqrt P.ν) := by
  obtain ⟨v,_,l,k,u⟩ := h.radial
  obtain ⟨B,_,r⟩ := h.tight
  have slope := Tail.slope ((h.laws.and h.pos).mono fun _ z => z.1.radius z.2) l
  have hn := Real.sqrt_pos.mpr P.ν_pos
  refine ⟨Real.sqrt P.ν * v,comparable h.far hn h.scale,?_,h.first l,?_⟩
  · apply (h.scale.mul slope).congr'
    filter_upwards [h.pos] with t ht
    change P.size t / _ * _ = P.size t / t
    rw [← mul_div_assoc,div_mul_cancel₀ _ ht.ne']
  refine ⟨fun t => P.ν * (P.ρ t)^2,
    fun t => P.ν * P.ρ t * P.outward t,
    fun t => P.ν * (P.outward t^2 + P.ρ t * P.radialForce t), P.μ * B^2,?_,?_⟩
  · filter_upwards [h.laws,h.pos,r] with t o ht hl
    have eq : P.I t - P.ν * (P.ρ t)^2 = P.μ * P.r t^2 := add_sub_cancel_right _ _
    rw [eq]
    have d := o.radius ht
    refine ⟨mul_nonneg P.μ_pos.le (sq_nonneg _),mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hl 2) P.μ_pos.le,?_,?_⟩
    · convert! (d.pow 2).const_mul P.ν using 1
      ring
    convert! ((d.const_mul P.ν).mul (o.speed ht)) using 1
    ring
  have limit := (h.scale.mul ((k.add u).const_mul P.ν))
  rw [show Real.sqrt P.ν*(P.ν*(2*P.κ + -P.κ))=P.κ*P.ν*Real.sqrt P.ν by ring] at limit
  apply limit.congr'
  filter_upwards [h.pos] with t ht
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt P.ν_pos.le]
  change _ = P.size t * _
  field_simp
  ring

end ThreeBody.Space.Binary.Path
end
end

/-! ## Comparing two bounded remainders -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail

lemma right {R : ℝ → Prop} (h : ∀ᶠ x in atTop, R x) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ s in 𝓝[>] t, R s := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T] with t ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hT s (ht.trans (show t < s from hs).le)

variable {p F V : Scalar} {a b c e : ℝ}

/-- If F lies below the common inertia, then its acceleration cannot carry
a larger coefficient of the reciprocal radius than the exterior model. -/
theorem Model.upper (m : Model p a b) (low : ∀ᶠ t in atTop, F t ≤ p t)
    (d : ∀ᶠ t in atTop, HasDerivAt F (2 * V t) t ∧ ContinuousAt V t ∧
       ∀ᶠ s in 𝓝[>] t, ∃ w, c ≤ Real.sqrt (p s)*(w-a^2) ∧ HasDerivAt V w s) :
    c ≤ b := by
  by_contra! h
  obtain ⟨z,hz,hc⟩ := exists_between h
  obtain ⟨S,X,Y,C,good,lim⟩ := m.outer
  let K := |a|+1
  have hk : a < K := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  have kp : 0 < K := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have q : ∀ᶠ s : ℝ in atTop, 0 < s ∧ 0 < Real.sqrt (p s) ∧ Real.sqrt (p s) ≤ K*s ∧
      Real.sqrt (p s)*(Y s-a^2) < z ∧ HasDerivAt X (Y s) s := by
    filter_upwards [eventually_gt_atTop 0,m.grows.eventually (eventually_gt_atTop 0),
      m.slope.eventually (gt_mem_nhds hk),lim.eventually (gt_mem_nhds hz),good]
      with s hp hr ht hv g
    exact ⟨hp,hr,((div_lt_iff₀ hp).mp ht).le,hv,g.2.2.2⟩
  refine curvature (f := fun t => (F t-S t)/2) (v := fun t => V t-X t)
    (b := C/2) (div_pos (sub_pos.mpr hc) kp) ?_ ?_
  · filter_upwards [low,good] with t ht g
    linarith only [ht,g.2.1]
  filter_upwards [d,good,right q] with t hd g hq
  refine ⟨?_,hd.2.1.sub g.2.2.2.continuousAt,?_⟩
  · convert! (hd.1.fun_sub g.2.2.1).div_const 2 using 1
    ring
  filter_upwards [hd.2.2,hq] with s hs t₁
  obtain ⟨w,hw,hV⟩ := hs
  obtain ⟨hp,hr,ht,hv,hX⟩ := t₁
  refine ⟨w-Y s,?_,hV.fun_sub hX⟩
  have e : c-z < Real.sqrt (p s)*(w-Y s) := by linarith only [hv,hw]
  have h₀ : 0 < w-Y s := pos_of_mul_pos_right ((sub_pos.mpr hc).trans e) hr.le
  rw [div_div]
  exact (div_lt_iff₀ (mul_pos kp hp)).mpr (by
    linarith only [e,mul_le_mul_of_nonneg_right ht h₀.le])

lemma Model.compare (m : Model p a b) (n : Model p a c) : c ≤ b := by
  obtain ⟨F,V,W,C,d,l⟩ := n.outer
  by_contra! h
  obtain ⟨k,hk,hc⟩ := exists_between h
  refine hk.not_ge (m.upper (V := V) (d.mono fun t r => show F t ≤ p t from sub_nonneg.mp r.1) ?_)
  filter_upwards [d,right (d.and (l.eventually (lt_mem_nhds hc)))] with t g r
  exact ⟨g.2.2.1,g.2.2.2.continuousAt,r.mono fun s u => ⟨W s,u.2.le,u.1.2.2.2⟩⟩

theorem Model.unique (m : Model p a b) (n : Model p e c) : b = c := by
  obtain rfl := tendsto_nhds_unique m.slope n.slope
  exact le_antisymm (n.compare m) (m.compare n)

end ThreeBody.Space.Tail
end
end

/-!
## Bounds for the potential

Sundman's lower bound follows by summing the tangent inequality for
the reciprocal square root at the weighted mean squared distance.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail
open Sundman Flyout

def monopole (M : Masses) := (M.G*M.total) * outerMass M * Real.sqrt (outerMass M)

lemma ν_pos (M : Masses) : 0 < outerMass M :=
  div_pos (mul_pos M.h₁ (add_pos M.h₂ M.h₃)) M.total_pos

lemma μ_pos (M : Masses) : 0 < innerMass M :=
  div_pos (mul_pos M.h₂ M.h₃) (add_pos M.h₂ M.h₃)

lemma excess (M : Masses) : outerMass M < weight M := by
  rw [weight,outerMass,mul_add,add_div,add_comm (_ / _) (M.m₂*M.m₃/M.total),add_assoc]
  exact lt_add_of_pos_left _ (div_pos (mul_pos M.h₂ M.h₃) M.total_pos)

lemma weight_pos (M : Masses) : 0 < weight M := (ν_pos M).trans (excess M)

lemma grow {x y k : ℝ} (hk : 0 < k) (hx : 0 < x) (h : x < y) :
    k*x*Real.sqrt x < k*y*Real.sqrt y :=
  mul_lt_mul (mul_lt_mul_of_pos_left h hk) (Real.sqrt_le_sqrt h.le)
    (Real.sqrt_pos.mpr hx) (mul_pos hk (hx.trans h)).le

lemma less (M : Masses) : monopole M < kappa M :=
  grow (mul_pos M.grav M.total_pos) (ν_pos M) (excess M)

private lemma tangent {a x u d : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hu : 0 < u) (hd : 0 < d) :
    a*(3*u*d^2-u^3*x^2) ≤ 2*d^3*(a/x) := by
  rw [←mul_div_assoc,le_div_iff₀ hx]
  linear_combination a * mul_nonneg (sq_nonneg (u*x-d)) (by positivity : 0 ≤ u*x+2*d)

lemma potential (M : Masses) {Q : Triple3} (h : Sundman.ordinary Q) (hi : 0 < M.spread Q) :
    kappa M ≤ Real.sqrt (M.spread Q)*M.binding Q := by
  let x := ‖Q.2.1-Q.1‖
  let y := ‖Q.2.2-Q.2.1‖
  let z := ‖Q.2.2-Q.1‖
  let a := M.m₁*M.m₂/M.total
  let b := M.m₂*M.m₃/M.total
  let c := M.m₁*M.m₃/M.total
  let d := Real.sqrt (M.spread Q)
  let u := Real.sqrt (weight M)
  have ht := M.total_pos
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hu : 0 < u := Real.sqrt_pos.mpr (weight_pos M)
  have hd : 0 < d := Real.sqrt_pos.mpr hi
  have du : d^2 = M.spread Q := Real.sq_sqrt hi.le
  have wu : u^2 = weight M := Real.sq_sqrt (weight_pos M).le
  rw [ordinary_edges] at h
  have hx : 0 < x := norm_pos_iff.mpr h.1
  have hy : 0 < y := norm_pos_iff.mpr h.2.1
  have hz : 0 < z := norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp h.2.2).symm)
  have t : a*x^2+b*y^2+c*z^2 = d^2 := by
    rw [du,Masses.spread,Masses.relative]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  have p : M.binding Q = M.G*M.total*(a/x+b/y+c/z) := by
    simp only [Masses.binding,a,b,c,x,y,z,div_eq_mul_inv]
    field_simp
  have e : u^3 ≤ d*(a/x+b/y+c/z) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*d^2 by positivity)
    have w : a+b+c = u^2 := wu.symm
    linear_combination
      tangent (a := a) (by unfold a; positivity) hx hu hd +
      tangent (a := b) (by unfold b; positivity) hy hu hd +
      tangent (a := c) (by unfold c; positivity) hz hu hd +
      u^3*t - 3*u*d^2*w
  rw [p,kappa]
  change M.G*M.total*weight M*u ≤ d*_
  calc
    _ = M.G*M.total*u^3 := by rw [←wu]; ring
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_left e (mul_pos M.grav ht).le
      linarith only [q]

end ThreeBody.Space.Tail
end
end

/-!
## Comparing futures in physical time

Cycle the labels so that the pair under consideration always has labels 2 and 3.
The inertia, potential and total internal energy are unchanged by this operation.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail
open Tidal.LongRange Tidal.Ejection Sundman

structure Run where
  M : Masses
  e : ℝ
  D : Set ℝ
  f : ℝ → Triple3
  laws : Flight M e D f
  full : Ici 0 ⊆ D

namespace Run
variable (x : Run) {t : ℝ}

def rot : Run := ⟨Cycle.masses x.M,x.e,x.D,Tidal.Ejection.Cycle.next x.f,Cycle.flight x.laws,x.full⟩
def p := inertiaAt x.M x.f
def q (t : ℝ) := Real.sqrt (x.p t)
def U (t : ℝ) := x.M.binding (x.f t)
def J (t : ℝ) := deriv x.p t/2
def r (t : ℝ) := ‖rightGap (x.f t)‖
def frame := Binary.frame x.M x.e x.f 0

lemma law (ht : 0 ≤ t) : Physical x.M x.e x.f t := x.laws.laws t (x.full ht)
lemma pos (ht : 0 ≤ t) : 0 < x.p t := (x.law ht).apart
lemma qpos (ht : 0 ≤ t) : 0 < x.q t := Real.sqrt_pos.mpr (x.pos ht)
lemma qsq (ht : 0 ≤ t) : x.q t ^ 2 = x.p t := Real.sq_sqrt (x.pos ht).le
lemma cont (ht : 0 ≤ t) : ContinuousAt x.r t :=
  ((x.law ht).cont.snd.snd.sub (x.law ht).cont.snd.fst).norm
lemma nonneg (t) : 0 ≤ x.r t := norm_nonneg _

lemma same : x.rot.p = x.p := funext fun s => Cycle.spread x.M (x.f s)
lemma scalar : x.rot.q = x.q := by unfold q; rw [same]
lemma energy : x.rot.U = x.U := by
  funext t
  have h := Cycle.energy x.M (x.f t) (x.f t)
  unfold Masses.energyOf at h
  rw [Cycle.spread] at h
  exact (sub_right_inj.mp h)

lemma weight : Sundman.weight x.rot.M = Sundman.weight x.M := by
  change Sundman.weight (Cycle.masses x.M) = _
  simp only [Sundman.weight,Cycle.total]
  unfold Cycle.masses
  ring

lemma proper (ht : 0 ≤ t) : ∀ᶠ s in 𝓝[>] t, rightGap (x.f s) ≠ 0 := by
  by_cases e : rightGap (x.f t) = 0
  · obtain ⟨_,d,hd,h⟩ := (x.law ht).second (sub_eq_zero.mp e).symm
    have hn : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    filter_upwards [(h.eventually (isOpen_ne.mem_nhds hn)).filter_mono (nhdsGT_le_nhdsNE t)]
      with s hs
    intro hz
    apply hs
    change unitEdge (rightGap (x.f s)) = 0
    simp [unitEdge,hz]
  exact (((x.law ht).cont.snd.snd.sub (x.law ht).cont.snd.fst).eventually_ne e).filter_mono
    nhdsWithin_le_nhds

lemma lawsAt (ht : 0 ≤ t) :
    HasDerivAt x.p (2*x.J t) t ∧ ContinuousAt x.J t ∧ ∀ᶠ s in 𝓝[>] t, ordinary (x.f s) := by
  have g := (Binary.observe x.laws (x.full ht) (C := 1-2*x.e) (by linarith)).1
  refine ⟨?_,?_,?_⟩
  · rw [J,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact g.smooth.self_of_nhds.hasDerivAt
  · have hc : ContinuousAt (fun s => (1-2*x.e)*s) t := continuousAt_const.mul continuousAt_id
    convert! g.cont.self_of_nhds.sub hc using 1
    funext s
    exact (add_sub_cancel_right (x.J s) _).symm
  filter_upwards [x.proper ht,x.rot.proper ht,x.rot.rot.proper ht] with s h i j
  exact (ordinary_edges _).mpr ⟨j,h,i⟩

lemma frameI : x.frame.I = x.p := Binary.frame_I
lemma force : x.U t = x.frame.μ*x.frame.k*(x.frame.r t)⁻¹ + x.frame.U t := Binary.potential

lemma regular (ht : 0 ≤ t) (h : ordinary (x.f t)) : x.frame.Ordinary t :=
  Binary.regular x.laws (x.full ht) h

lemma rate (ht : 0 ≤ t) (h : ordinary (x.f t)) : x.J t = x.frame.J t := by
  rw [J,←frameI,(x.regular ht h).dI.deriv,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma accel (ht : 0 < t) (h : ordinary (x.f t)) : HasDerivAt x.J (2*x.e+x.U t) t := by
  rw [force,←add_assoc]
  apply (x.regular ht.le h).dJ.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht,ordinary_near (x.law ht.le).cont h] with s hs h'
  exact x.rate (le_of_lt hs) h'

end Run
end ThreeBody.Space.Tail
end
end

/-! ## Testing the kinetic energy against the scalar observation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path

lemma Ordinary.cauchy {P : Path} {t : ℝ} (o : P.Ordinary t) :
    P.J t ^ 2 ≤ P.I t * (2*(P.e + (P.μ*P.k*(P.r t)⁻¹ + P.U t))) := by
  rw [←o.kinetic]
  have hm := P.μ_pos
  have hn := P.ν_pos
  have h : |P.J t| ≤ P.μ*(‖P.X t‖*‖P.v t‖) + P.ν*(‖P.Y t‖*‖P.w t‖) := by
    unfold J H
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hm,abs_of_pos hn]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hm.le)
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hn.le)
  rw [←sq_abs (P.J t)]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  unfold I
  linear_combination P.μ*P.ν * sq_nonneg (‖P.X t‖*‖P.w t‖-‖P.Y t‖*‖P.v t‖)

end ThreeBody.Space.Binary.Path

namespace ThreeBody.Space.Tail.Run
open Sundman
variable (x : Run) {t a b : ℝ}

lemma cauchy (ht : 0 ≤ t) (h : ordinary (x.f t)) : (x.J t/x.q t)^2 ≤ 2*(x.e+x.U t) := by
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos (x.qpos ht)),x.qsq ht,mul_comm,
    ←x.frameI,x.rate ht h,x.force]
  exact (x.regular ht h).cauchy

/-- If the exterior coefficient lies below the universal potential bound,
any second realization has too little energy to disperse into three bodies. -/
theorem gap (m : Model x.p a b) (h : b < kappa x.M) : 2*x.e < a^2 := by
  by_contra! he
  apply h.not_ge
  refine m.upper (F := x.p) (V := x.J) (Eventually.of_forall fun _ => le_rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨r,c,n⟩ := x.lawsAt ht.le
  refine ⟨r,c,?_⟩
  filter_upwards [n,self_mem_nhdsWithin] with s hs st
  have h₀ := lt_trans ht (show t < s from st)
  refine ⟨_,?_,x.accel h₀ hs⟩
  exact (potential x.M hs (x.pos h₀.le)).trans
    (mul_le_mul_of_nonneg_left (by unfold U; linarith only [he]) (x.qpos h₀.le).le)

theorem away (m : Model x.p a b) (h : b < kappa x.M) :
    ∃ δ > 0, ∀ᶠ t in atTop, ordinary (x.f t) → δ < x.U t := by
  obtain ⟨k,hk,hl⟩ := exists_between (x.gap m h)
  refine ⟨(k-2*x.e)/2,by linarith only [hk],?_⟩
  filter_upwards [eventually_ge_atTop 0,(m.first.pow 2).eventually (lt_mem_nhds hl)] with t ht hu
  intro ho
  have hi : k < (x.J t / x.q t)^2 := hu
  linarith only [hi,x.cauchy ht ho]

end ThreeBody.Space.Tail.Run
end
end

/-! ## The diameter and the square root of inertia are comparable -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail.Run
open Tidal.LongRange Tidal.LongRange.Inertia Tidal.Ejection

variable (x : Run) {t : ℝ}

def span := spanAt x.f
def C := Real.sqrt (Sundman.weight x.M)

lemma Cpos : 0 < x.C := Real.sqrt_pos.mpr (weight_pos _)

lemma diameter (t) : x.span t = max (x.rot.rot.r t) (max (x.r t) (x.rot.r t)) := by
  unfold span spanAt Tidal.Ejection.diameter
  rw [norm_sub_rev (x.f t).2.2 (x.f t).1]
  rfl

lemma perm : x.rot.span = x.span := by
  funext t
  rw [diameter,diameter]
  change max (x.r t) (max (x.rot.r t) (x.rot.rot.r t)) = _
  ac_rfl

lemma edge (t) : x.r t ≤ x.span t := by
  rw [diameter]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma triangle (t) : x.span t ≤ x.r t + x.rot.r t := by
  rw [diameter]
  refine max_le ?_ (max_le (le_add_of_nonneg_right (x.rot.nonneg t))
    (le_add_of_nonneg_left (x.nonneg t)))
  have h := dist_triangle (x.f t).2.1 (x.f t).2.2 (x.f t).1
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev (x.f t).2.1 (x.f t).2.2,norm_sub_rev (x.f t).2.2 (x.f t).1] at h
  exact h

lemma diameter_bound (ht : 0 ≤ t) : x.q t ≤ x.C*x.span t := by
  have hp := x.Cpos
  have h := (x.nonneg t).trans (x.edge t)
  apply le_of_sq_le_sq _ (mul_nonneg hp.le h)
  rw [x.qsq ht,mul_pow,C,Real.sq_sqrt (weight_pos _).le,Sundman.weight]
  rw [p, inertiaAt,Masses.spread,Masses.relative]
  simp only [real_inner_self_eq_norm_sq,add_mul]
  have m := x.M.total_pos
  have i := x.M.h₁
  have j := x.M.h₂
  have k := x.M.h₃
  have a := x.rot.rot.edge t
  have b := x.rot.edge t
  rw [perm,perm] at a
  rw [perm] at b
  rw [norm_sub_rev (x.f t).2.2 (x.f t).1]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.rot.rot.nonneg t) a 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.nonneg t) (x.edge t) 2) (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x.rot.nonneg t) b 2) (by positivity))

lemma edge_bound : ∃ a > 0, ∀ t ≥ 0, x.r t ≤ a*x.q t := by
  have hm := x.frame.μ_pos
  have h := Real.sqrt_pos.mpr hm
  refine ⟨_,inv_pos.mpr h,?_⟩
  intro t ht
  rw [inv_mul_eq_div,le_div_iff₀ h]
  apply le_of_sq_le_sq _ (x.qpos ht).le
  rw [mul_pow,Real.sq_sqrt hm.le,x.qsq ht,←frameI,Binary.Path.I,mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg x.frame.ν_pos.le (sq_nonneg _))

lemma scale : ∃ a > 0, ∀ t ≥ 0, x.span t ≤ a*x.q t := by
  obtain ⟨a,ha,hu⟩ := x.edge_bound
  obtain ⟨b,hb,hv⟩ := x.rot.edge_bound
  rw [scalar] at hv
  refine ⟨_,add_pos ha hb,?_⟩
  intro t ht
  rw [add_mul]
  exact (x.triangle t).trans (add_le_add (hu t ht) (hv t ht))

end ThreeBody.Space.Tail.Run
end
end

#print axioms ThreeBody.Space.Tail.curvature
#print axioms ThreeBody.Space.Tail.slope
#print axioms ThreeBody.Space.Tail.radial
#print axioms ThreeBody.Space.Binary.Path.conserved
#print axioms ThreeBody.Space.Binary.Path.Close.scale
#print axioms ThreeBody.Space.Binary.Path.Close.pull
#print axioms ThreeBody.Space.Binary.Path.Close.internal
#print axioms ThreeBody.Space.Binary.Path.Close.model
#print axioms ThreeBody.Space.Tail.Model.unique
#print axioms ThreeBody.Space.Tail.potential
#print axioms ThreeBody.Space.Tail.Run.lawsAt
#print axioms ThreeBody.Space.Tail.Run.accel
#print axioms ThreeBody.Space.Tail.Run.cauchy
#print axioms ThreeBody.Space.Tail.Run.away
#print axioms ThreeBody.Space.Tail.Run.scale
#print axioms ThreeBody.Space.Tail.Run.diameter_bound
