module

public import ThreeBody.Impact
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Convergence of Newtonian velocities from positions and accelerations -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x v g : ℕ → ℝ → E} {y : ℝ → E} {t r : ℝ} {u : E}

def Joint (x : ℕ → ℝ → E) (t : ℝ) (u : E) :=
  Tendsto (fun p : ℕ × ℝ => x p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 u)

omit [NormedSpace ℝ E] in
lemma Joint.point (h : Joint x t u) : Tendsto (fun n => x n t) atTop (𝓝 u) :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma Joint.deriv (ht : t ∈ inside) (hv : Joint v t u)
    (dx : ∀ n, ∀ s ∈ inside, HasDerivAt (x n) (v n s) s)
    (hx : ∀ s ∈ inside, Tendsto (fun n => x n s) atTop (𝓝 (y s))) :
    HasDerivAt y u t := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (f := x) (f' := v) (g' := fun _ => u)
  · apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
    rwa [dist_comm]
  · filter_upwards [tendsto_snd.eventually (Ioo_mem_nhds ht.1 ht.2)] with n hn
    exact dx _ _ hn
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hx s hs

lemma derivative_ball (ht : t ∈ inside) (hg : Joint g t u)
    (dv : ∀ n, ∀ s ∈ inside, HasDerivAt (v n) (g n s) s) :
    ∃ r > 0, Metric.ball t r ⊆ inside ∧ ∀ᶠ n in atTop, ∀ s ∈ Metric.ball t r,
      ‖v n s - v n t‖ ≤ (‖u‖+1)*‖s-t‖ := by
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp
    (hg.norm.eventually (gt_mem_nhds (lt_add_one ‖u‖)))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds ht.1 ht.2) hq)
  have hs : Metric.ball t r ⊆ inside := fun _ h => (hr' h).1
  refine ⟨r,hr,hs,?_⟩
  filter_upwards [hp] with n hn
  intro s h
  exact (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (dv n a (hs ha)).hasDerivWithinAt)
    (fun a ha => (hh hn (hr' ha).2).le) (Metric.mem_ball_self hr) h

lemma secant_bound {f w : ℝ → E} {C : ℝ} (hr : 0 < r)
    (hd : ∀ s ∈ Metric.ball t r, HasDerivAt f (w s) s)
    (hw : ∀ s ∈ Metric.ball t r, ‖w s-w t‖ ≤ C) {s : ℝ}
    (hs : s ∈ Metric.ball t r) (hne : s ≠ t) :
    dist ((s-t)⁻¹ • (f s-f t)) (w t) ≤ C := by
  let F (z : ℝ) := f z - (z-t) • w t
  have hd' (z : ℝ) (hz : z ∈ Metric.ball t r) : HasDerivAt F (w z-w t) z := by
    have he := (hd z hz).sub (((hasDerivAt_id' z).sub_const t).smul_const (w t))
    rw [one_smul] at he
    exact he
  have h := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd' z hz).hasDerivWithinAt) hw (Metric.mem_ball_self hr) hs
  have he : (s-t)⁻¹ • (f s-f t) - w t = (s-t)⁻¹ • (F s-F t) := by
    unfold F
    rw [sub_self,zero_smul,sub_zero,smul_sub,smul_sub,smul_sub,inv_smul_smul₀ (sub_ne_zero.mpr hne)]
    module
  rw [dist_eq_norm,he,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
    mul_comm]
  exact h

lemma velocity_cauchy (ht : t ∈ inside) (hg : Joint g t u)
    (dx : ∀ n, ∀ s ∈ inside, HasDerivAt (x n) (v n s) s)
    (dv : ∀ n, ∀ s ∈ inside, HasDerivAt (v n) (g n s) s)
    (hx : ∀ s ∈ inside, Tendsto (fun n => x n s) atTop (𝓝 (y s))) :
    CauchySeq (fun n => v n t) := by
  obtain ⟨r,hr,hsub,hb⟩ := derivative_ball ht hg dv
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr
    (show 0 < (ε/4)/(‖u‖+1) by positivity))
  obtain ⟨har,hae⟩ := lt_min_iff.mp ha'
  have hi := Metric.ball_subset_ball har.le (x := t)
  let s := t+a/2
  have hs : s ∈ Metric.ball t a := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold s
    constructor <;> linarith
  let S (n : ℕ) := (s-t)⁻¹ • (x n s-x n t)
  have hu : CauchySeq S :=
    (((hx s (hsub (hi hs))).sub (hx t ht)).const_smul (s-t)⁻¹).cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos hε)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hb
  have hv (n : ℕ) (hn : max N K ≤ n) : dist (S n) (v n t) ≤ ε/4 := by
    apply secant_bound ha (fun z hz => dx _ _ (hsub (hi hz))) _ hs
      (show s ≠ t by unfold s; linarith)
    intro z hz
    refine (hK n ((le_max_right _ _).trans hn) z (hi hz)).trans ?_
    rw [Metric.mem_ball,dist_eq_norm] at hz
    rw [mul_comm]
    exact (le_of_lt ((lt_div_iff₀ (by positivity : 0 < ‖u‖+1)).mp (hz.trans hae)))
  refine ⟨max N K,?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt (dist_triangle4 _ (S m) (S n) _)
  rw [dist_comm (v m t)]
  linarith only [hv m hm,hv n hn,hN m ((le_max_left _ _).trans hm)
    n ((le_max_left _ _).trans hn)]


lemma joint_velocity (ht : t ∈ inside) (hg : Joint g t u)
    (dv : ∀ n, ∀ s ∈ inside, HasDerivAt (v n) (g n s) s)
    {w : E} (hw : Tendsto (fun n => v n t) atTop (𝓝 w)) : Joint v t w := by
  obtain ⟨r,hr,_,hb⟩ := derivative_ball ht hg dv
  have hlim : Tendsto (fun p : ℕ × ℝ => (‖u‖+1)*‖p.2-t‖ + dist (v p.1 t) w)
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
    have hd : Tendsto (fun s => (‖u‖+1)*‖s-t‖) (𝓝 t) (𝓝 0) := by
      simpa using (((continuous_id.sub (continuous_const (y := t))).norm.const_mul (‖u‖+1)).tendsto t)
    simpa only [Function.comp_def,add_zero] using
      (hd.comp tendsto_snd).add ((tendsto_iff_dist_tendsto_zero.mp hw).comp tendsto_fst)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [hb.prod_mk (Metric.ball_mem_nhds t hr)] with p hp
  apply (dist_triangle _ (v p.1 t) w).trans
  rw [dist_eq_norm]
  exact add_le_add (hp.1 _ hp.2) le_rfl

theorem position_deriv [CompleteSpace E] (ht : t ∈ inside) (hg : Joint g t u)
    (dx : ∀ n, ∀ s ∈ inside, HasDerivAt (x n) (v n s) s)
    (dv : ∀ n, ∀ s ∈ inside, HasDerivAt (v n) (g n s) s)
    (hx : ∀ s ∈ inside, Tendsto (fun n => x n s) atTop (𝓝 (y s))) :
    HasDerivAt y (deriv y t) t ∧ Joint v t (deriv y t) := by
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (velocity_cauchy ht hg dx dv hx)
  have hj := joint_velocity ht hg dv hw
  have hh := hj.deriv ht dx hx
  rw [hh.deriv]
  exact ⟨hh,hj⟩

end Variational

end ThreeBody
