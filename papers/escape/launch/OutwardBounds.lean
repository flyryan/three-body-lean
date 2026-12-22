import PathForceNewton

/-! A one-sided escape test on the two consecutive position and velocity
columns. All norms on `Point` are sup norms, not physical edge lengths. -/
namespace Three.Outward
noncomputable section
open RealPhase RealPhase.Data Set Filter Topology

structure Start (m : Data) (q v : Point) (d a : ℝ) : Prop where
  gap : 0 < d
  budget : 0 < a
  force : 3*m.G*m.mass < a*d^2
  away : ∀ e, ∃ i, d < edgeAt q e i ∧ d+2*a < edgeAt v e i

variable {m : Data} {q v : Point} {d a s t : ℝ} {I : Set ℝ} {z : ℝ → State}

lemma coord (q : Point) (e : Edge) (i : Fin 3) :
    |edgeAt q e i| ≤ RealPhase.dist q e := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (RealPhase.sq_nonneg _)]
  generalize edgeAt q e = x
  unfold dot3
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma coeff (m : Data) (e : Edge) (i : Idx) : |PathForce.coeff m e i| ≤ m.mass := by
  have p := m.h₁
  have r := m.h₂
  have s := m.h₃
  cases e <;> cases i <;>
    simp only [PathForce.coeff, Sum.elim_inl, Sum.elim_inr, leftMass, rightMass, mass,
      abs_le] <;> constructor <;> linarith

lemma term (m : Data) {r : ℝ} (hr : 0 < r) (e : Edge) (h : r ≤ RealPhase.dist q e)
    (i : Idx) : |PathForce.coeff m e i * PathForce.component q e i| ≤ m.mass / r^2 := by
  have pos := hr.trans_le h
  rw [abs_mul, PathForce.component, abs_mul, abs_pow, abs_inv, abs_of_pos pos]
  apply le_trans (mul_le_mul (coeff m e i)
    (mul_le_mul_of_nonneg_left (coord q e (PathForce.axis i)) (by positivity))
    (by positivity) m.mass_pos.le)
  calc
    _ = m.mass / RealPhase.dist q e ^ 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left m.mass_pos.le (by positivity)
      (pow_le_pow_left₀ hr.le h 2)

lemma acceleration (h : Start m q v d a) {x : State} (ht : 0 ≤ t)
    (g : ∀ e, d*(1+t) < RealPhase.dist x.1 e) :
    ‖(m.drift x).2‖ ≤ a/(1+t)^2 := by
  have r := h.gap
  have b := h.budget
  have pos : 0 < d*(1+t) := by positivity
  have ok : (m.body x.1).apart := by
    rw [← Triple.admissible, m.body_pair]
    exact fun e => (pos.trans (g e)).ne'
  have f := m.actual_force ok x.2
  rw [PathForce.physical, m.body_pair, Prod.mk.eta] at f
  rw [f, norm_smul, Real.norm_eq_abs, abs_of_pos m.hG]
  have u : ‖PathForce.A m x.1‖ ≤ 3 * (m.mass / (d*(1+t))^2) := by
    apply (pi_norm_le_iff_of_nonneg (by have := m.mass_pos; positivity)).mpr
    intro i
    rw [Real.norm_eq_abs, PathForce.A, abs_neg]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    linarith only [term m pos .x (g .x).le i, term m pos .y (g .y).le i,
      term m pos .z (g .z).le i]
  refine (mul_le_mul_of_nonneg_left u m.hG.le).trans ?_
  field_simp
  linarith only [h.force]

/-- Integrating the acceleration from any date, not just from launch,
also supplies the Cauchy estimate at infinity. -/
lemma impulse (c : m.Motion I z) (h : Start m q v d a)
    (hs : 0 ≤ s) (st : s ≤ t) (sub : Icc s t ⊆ I)
    (g : ∀ u ∈ Ico s t, ∀ e, d*(1+u) < RealPhase.dist (z u).1 e) :
    ‖(z t).2 - (z s).2‖ ≤ a/(1+s) - a/(1+t) := by
  have vel (u) (i : u ∈ Icc s t) := (c.second (sub i)).sub_const (z s).2
  have major (u) (i : u ∈ Icc s t) :
      HasDerivAt (fun w => a/(1+s) - a/(1+w)) (a/(1+u)^2) u := by
    have p : 0 < 1+u := by linarith [i.1]
    convert! ((hasDerivAt_const u a).div ((hasDerivAt_id' u).const_add 1)
      p.ne').const_sub (a/(1+s)) using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun u i => (vel u i).continuousAt.continuousWithinAt)
    (fun u i => (vel u (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (by simp) (fun u i => (major u i).continuousAt.continuousWithinAt)
    (fun u i => (major u (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (fun u i => acceleration h (hs.trans i.1) (g u i)) (right_mem_Icc.mpr st)

lemma position (c : m.Motion I z) (o : 0 ∈ I) (ht : t ∈ I) (p : 0 ≤ t)
    (init : z 0 = (q,v)) (prior : ∀ u ∈ Ico 0 t, ‖(z u).2-v‖ ≤ a) :
    ‖(z t).1 - t • v - q‖ ≤ a*t := by
  have f (u) (i : u ∈ Icc 0 t) :
      HasDerivAt (fun w => (z w).1 - w • v) ((z u).2-v) u :=
    (c.first (c.interval.Icc_subset o ht i)).sub
      (by simpa only [one_smul] using (hasDerivAt_id' u).smul_const v)
  simpa only [init,zero_smul,sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u i => (f u i).hasDerivWithinAt) prior t (right_mem_Icc.mpr p)

lemma separation (h : Start m q v d a) {w : Point} (p : 0 ≤ t)
    (err : ‖w - t • v - q‖ ≤ a*t) (e : Edge) : d*(1+t) < RealPhase.dist w e := by
  obtain ⟨i,r,b⟩ := h.away e
  have B (j : Idx) := (norm_le_pi_norm _ j).trans err
  simp only [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply,smul_eq_mul,abs_le] at B
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (coord w e i))
  have bt := mul_le_mul_of_nonneg_right b.le p
  have at' := mul_nonneg h.budget.le p
  cases e <;> simp only [at_z,Pi.add_apply,at_x,at_y] at * <;>
    linarith only [r,bt,at',B (.inl i),B (.inr i)]

lemma deviation (c : m.Motion I z) (o : 0 ∈ I) (init : z 0 = (q,v))
    (h : Start m q v d a) (ht : t ∈ I) (p : 0 ≤ t) : ‖(z t).2-v‖ < a := by
  let f (u : ℝ) := ‖(z u).2-v‖
  have sub := c.interval.Icc_subset o ht
  have cont : ContinuousOn f (Icc 0 t) := fun u i =>
    ((c.second (sub i)).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  by_contra! bad
  obtain ⟨s,⟨hs,large⟩,least⟩ :=
    (cont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc a).exists_isMinOn
      (f := id) ⟨t,right_mem_Icc.mpr p,bad⟩ continuousOn_id
  have prior (u) (i : u ∈ Ico 0 s) : ‖(z u).2-v‖ ≤ a := by
    by_contra! gt
    exact i.2.not_ge (least (show u ∈ Icc 0 t ∩ f ⁻¹' Ici a from
      ⟨⟨i.1,i.2.le.trans hs.2⟩,gt.le⟩))
  have k := impulse c h le_rfl hs.1 (c.interval.Icc_subset o (sub hs)) (fun u i =>
    separation h i.1 (position c o (sub ⟨i.1,i.2.le.trans hs.2⟩) i.1 init
      (fun x j => prior x ⟨j.1,j.2.trans i.2⟩)))
  simp only [init,add_zero,div_one] at k
  exact (k.trans_lt (sub_lt_self _ (div_pos h.budget (by linarith [hs.1])))).not_ge large

end
end Three.Outward
