import OutwardRay
import CycleTipsLimit

/-! The terminal velocity is enclosed by a launch box. A two-coordinate
minor and one unequal pair of speeds certify the hypothesis at infinity. -/
namespace Three.Outward
noncomputable section
open RealPhase RealPhase.Data Set Filter Topology

variable {m : Data} {q v b : Point} {d a : ℝ} {I : Set ℝ} {z : ℝ → State}

lemma terminal (c : m.Motion I z) (init : z 0 = (q,v)) (ray : Ici 0 ⊆ I)
    (h : Start m q v d a) :
    ∃ b, Tendsto (fun t => (z t).2) atTop (𝓝 b) ∧ ‖b-v‖ ≤ a := by
  have o := ray self_mem_Ici
  have cy : Cauchy (map (fun t => (z t).2) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε pos => ?_⟩
    have dec : Tendsto (fun s : ℝ => a/(1+s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    obtain ⟨s,hs,e⟩ := ((eventually_ge_atTop 0).and
      (dec.eventually (gt_mem_nhds (half_pos pos)))).exists
    have close (t) (i : s ≤ t) : Dist.dist (z t).2 (z s).2 < ε/2 := by
      rw [dist_eq_norm]
      have p := hs.trans i
      exact (impulse c h hs i (c.interval.Icc_subset (ray hs) (ray p))
        (fun _ j => lower c o init h (ray (hs.trans j.1)) (hs.trans j.1))).trans_lt
        ((sub_le_self _ (div_nonneg h.budget.le (by linarith))).trans_lt e)
    refine ⟨(fun t => (z t).2) '' Ici s,mem_map.mpr
      (mem_of_superset (Ici_mem_atTop s) (subset_preimage_image _ _)),?_⟩
    rintro _ ⟨u,i,rfl⟩ _ ⟨t,j,rfl⟩
    exact (dist_triangle_right _ _ (z s).2).trans_lt
      ((add_lt_add (close u i) (close t j)).trans_eq (add_halves ε))
  obtain ⟨b,hb⟩ := cauchy_map_iff_exists_tendsto.mp cy
  refine ⟨b,hb,le_of_tendsto (hb.sub tendsto_const_nhds).norm ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (deviation c o init h (ray ht) ht).le

lemma slope (c : m.Motion I z) (ray : Ici 0 ⊆ I)
    (lim : Tendsto (fun t => (z t).2) atTop (𝓝 b)) :
    Tendsto (fun t => t⁻¹ • (z t).1) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨s,hs⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp lim (ε/2) (half_pos pos)))
  let f (u : ℝ) := (z u).1 - u • b
  have small : Tendsto (fun t : ℝ => ‖f s‖ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop s,eventually_gt_atTop (0:ℝ),
    small.eventually (gt_mem_nhds (half_pos pos))] with t st ht sm
  have df (u) (j : u ∈ Icc s t) : HasDerivAt f ((z u).2-b) u :=
    (c.first (ray (hs u j.1).1)).sub
      (by simpa only [one_smul] using (hasDerivAt_id' u).smul_const b)
  have err := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u j => (df u j).hasDerivWithinAt)
    (fun u j => by simpa only [dist_eq_norm] using (hs u j.1).2.le)
    t (right_mem_Icc.mpr st)
  have eq : t⁻¹ • (z t).1 - b = t⁻¹ • f t := by
    rw [show f t = _ from rfl, smul_sub, inv_smul_smul₀ ht.ne']
  rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,
    ← div_eq_inv_mul,div_lt_iff₀ ht]
  linarith only [(norm_sub_norm_le _ _).trans err,(div_lt_iff₀ ht).mp sm,
    mul_nonneg pos.le (hs s le_rfl).1]

/-- Sufficient strict inequalities for one coordinate chart.
The velocities are the original ones; no terminal quantities are inputs. -/
structure Margins (v : Point) (a : ℝ) : Prop where
  x : a < edgeAt v .x 0
  y : a < edgeAt v .y 1
  minor : (|edgeAt v .x 1|+a) * (|edgeAt v .y 0|+a) <
    (edgeAt v .x 0-a) * (edgeAt v .y 1-a)
  speeds : (|edgeAt v .x 0|+a)^2 + (|edgeAt v .x 1|+a)^2 + (|edgeAt v .x 2|+a)^2 <
    (edgeAt v .y 1-a)^2

lemma Margins.ordinary (h : Margins v a) (e : ‖b-v‖ ≤ a) : CycleTips.ordinary b := by
  have p := (norm_nonneg _).trans e
  have bd (i : Idx) : |b i - v i| ≤ a := (norm_le_pi_norm _ i).trans e
  have upper (i : Idx) : |b i| ≤ |v i|+a := by
    linarith only [(abs_le.mp (bd i)).1,(abs_le.mp (bd i)).2,
      le_abs_self (v i),neg_le_abs (v i),le_abs_self (b i),
      abs_sub_abs_le_abs_sub (b i) (v i),bd i]
  have low (i : Idx) : v i-a ≤ b i := by linarith only [(abs_le.mp (bd i)).1]
  have x := h.x
  have y := h.y
  have u := h.minor
  have w := h.speeds
  simp only [at_x,at_y] at x y u w
  have py := sub_pos.mpr y
  have px := sub_pos.mpr x
  constructor
  · intro bad
    have eq := congrFun bad 2
    simp [ImpulseSieve.pole,cross,at_x,at_y] at eq
    have one := mul_le_mul (low (.inl 0)) (low (.inr 1)) py.le (px.le.trans (low _))
    have two := mul_le_mul (upper (.inl 1)) (upper (.inr 0)) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at two
    linarith only [eq,one,u,(le_abs_self _).trans two]
  rintro ⟨eq,_⟩
  have bound (i : Idx) : b i ^ 2 ≤ (|v i|+a)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (upper i) 2
  simp only [ImpulseSieve.speed,ImpulseSieve.norm2,dot3,at_x,at_y] at eq
  nlinarith only [eq,w,bound (.inl 0),bound (.inl 1),bound (.inl 2),
    pow_le_pow_left₀ py.le (low (.inr 1)) 2,sq_nonneg (b (.inr 0)),sq_nonneg (b (.inr 2))]

end
end Three.Outward
