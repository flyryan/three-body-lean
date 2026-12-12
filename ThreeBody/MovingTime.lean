module

public import ThreeBody.Conjecture50

/-! # Simultaneous continuity in the observation time and prescribed endpoint -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {Q : ℕ → Path E} {T t s : ℝ} {e u : E} {τ r : ℕ → ℝ}

omit [InnerProductSpace ℝ E] in
lemma moving {x : ℕ → ℝ → E} {p : E} {M : ℝ} (h : ∀ n, Modulus M (x n))
    (ht : t ∈ unit) (hr : ∀ n, r n ∈ unit) (hl : Tendsto r atTop (𝓝 t))
    (hx : Tendsto (fun n => x n t) atTop (𝓝 p)) :
    Tendsto (fun n => x n (r n)) atTop (𝓝 p) := by
  have hh (n : ℕ) : dist (x n (r n)) (x n t)^2 ≤ M*dist (r n) t := by
    rw [Real.dist_eq]
    rcases le_total t (r n) with a|a
    · rw [dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr a)]
      exact h n _ ht _ (hr n) a
    rw [dist_comm,dist_eq_norm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr a)]
    exact h n _ (hr n) _ ht a
  have hlim := ((hl.dist (tendsto_const_nhds (x := t))).const_mul M).sqrt
  rw [dist_self,mul_zero,Real.sqrt_zero] at hlim
  have hb := hlim.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [zero_add] at hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg)
  exact Eventually.of_forall fun n => (dist_triangle _ (x n t) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le (hh n)) le_rfl)

def view (T : ℝ) (P : Path E) := curve T (P.physical T)
lemma view_at (hp : 0 < T) (ht : t ∈ Ioc (0:ℝ) 1) :
    view T P t = P.shape t := by
  rcases ht.2.eq_or_lt with h|h
  · subst t
    simp only [view,curve_one,Path.shape,Path.I,Path.x_end P hp,Path.y_end P hp]
  rw [view,curve_at _ _ ⟨ht.1,h⟩]
  simp only [Path.shape,Path.I,Path.physical,mul_div_cancel_left₀ _ hp.ne']

lemma track_size (H : Track 0 T P) (ht : t ∈ Ioc (0:ℝ) 1) : 0 < P.I t := by
  rcases ht.2.eq_or_lt with he|he
  · subst t
    simpa only [Path.I,Path.x_end P H.time,Path.y_end P H.time] using H.limitArc.motion.end_positive
  simpa only [Path.I,Path.physical,mul_div_cancel_left₀ _ H.time.ne'] using
    H.limitArc.motion.I_pos (scaled_time H.time ⟨ht.1,he⟩)

lemma regular_view (F : ∀ n, Track 0 (τ n) (Q n)) (G : Track 0 T P)
    (C : Convergence equal (T^2) P Q) (hm : ∀ n, (Q n).I 1 = 1)
    (hr : ∀ n, r n ∈ unit) (hl : Tendsto r atTop (𝓝 t)) (ht : t ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => view (τ n) (Q n) (r n)) atTop (𝓝 (view T P t)) := by
  have hb (n : ℕ) : BoundedArc 4 (Q n) := (F n).control le_rfl (by rw [hm n,mul_one])
  have hx := moving (fun n => (hb n).mx) (Ioc_subset_Icc_self ht) hr hl (C.x _ (Ioc_subset_Icc_self ht))
  have hy := moving (fun n => (hb n).my) (Ioc_subset_Icc_self ht) hr hl (C.y _ (Ioc_subset_Icc_self ht))
  have hI := (hx.norm.pow 2).add (hy.norm.pow 2)
  have hi := (track_size G ht).ne'
  have hs : Tendsto (fun n => (Q n).shape (r n)) atTop (𝓝 (P.shape t)) :=
    ((hx.norm.pow 2).div hI hi).prodMk_nhds ((hx.inner hy).div hI hi)
  rw [view_at G.time ht]
  apply hs.congr'
  filter_upwards [hl.eventually (lt_mem_nhds ht.1)] with n hn
  exact (view_at (F n).time ⟨hn,(hr n).2⟩).symm

lemma near_pole (H : Track 0 T P) (hs : s ∈ inside) {ε : ℝ} (he : 0 < ε)
    (hz : 1-4*ε^2 < P.zeta s) (ht : t ∈ unit) (h : t < s) :
    dist (view T P t) pole < ε := by
  rcases ht.1.eq_or_lt with h0|h0
  · subst t; simpa [view,curve_zero] using he
  have hi : t ∈ inside := ⟨h0,h.trans hs.2⟩
  have hu := H.limitArc.motion.area_nonincreasing H.physical_free
    (scaled_time H.time hi) (scaled_time H.time hs)
    (mul_le_mul_of_nonneg_left h.le H.time.le)
  rw [P.zeta_at H.time,P.zeta_at H.time] at hu
  have hp := shape_identity (track_size H (Ioo_subset_Ioc_self hi))
  rw [view_at H.time (Ioo_subset_Ioc_self hi),pole,Prod.dist_eq,max_lt_iff,
    Real.dist_eq,Real.dist_eq,sub_zero]
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
    rw [sq_abs]
    linarith only [hp,hu,hz,sq_nonneg (P.shape t).2]
  apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  linarith only [hp,hu,hz,sq_nonneg ((P.shape t).1-1/2)]

lemma moving_view (F : ∀ n, Track 0 (τ n) (Q n)) (G : Track 0 T P)
    (C : Convergence equal (T^2) P Q) (hm : ∀ n, (Q n).I 1 = 1)
    (hr : ∀ n, r n ∈ unit) (hl : Tendsto r atTop (𝓝 t)) (ht : t ∈ unit) :
    Tendsto (fun n => view (τ n) (Q n) (r n)) atTop (𝓝 (view T P t)) := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    rw [show view T P 0 = pole from curve_zero T _]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu := (G.limitArc.motion.pole_limit G.physical_free).eventually
      (lt_mem_nhds (show 1-4*ε^2 < 1 from sub_lt_self _ (by positivity)))
    obtain ⟨a,ha,ha'⟩ := (hu.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT G.time))).exists
    have hs := shorter G.time ha'
    have hp : 1-4*ε^2 < P.zeta (a/T) := ha
    have hb := (C.zeta hs (track_size G (Ioo_subset_Ioc_self hs))).eventually (lt_mem_nhds hp)
    filter_upwards [hl.eventually (gt_mem_nhds hs.1),hb] with n hn hn'
    exact near_pole (F n) hs hε hn' (hr n) hn
  exact regular_view F G C hm hr hl ⟨he,ht.2⟩

end Shapes

end ThreeBody
