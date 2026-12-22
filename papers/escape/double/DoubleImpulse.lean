import OutwardExample

/-! A second impulse estimate, in Euclidean length on each edge. -/
namespace Three.DoubleImpulse
noncomputable section
open RealPhase RealPhase.Data Outward Outward.Example ExitPlane ImpulseSieve Set Filter Topology
local notation "d" => RealPhase.dist
variable {I : Set ℝ} {z : ℝ → State} {t : ℝ} {b : Point}

lemma gap (c : m.Motion I z) (init : z 0 = (q,v)) (ray : Ici 0 ⊆ I)
    (ht : 0≤t) (e : Edge) : 3+27*t ≤ d (z t).1 e := by
  have o := ray self_mem_Ici
  have err := position c o (ray ht) ht init
    (fun u h => (deviation c o init passes.start (ray h.1) h.1).le)
  have B (j : Idx) := (norm_le_pi_norm _ j).trans err
  simp only [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply,smul_eq_mul,abs_le,v,q,pack] at B
  let i : Fin 3 := if e=.x then 0 else 1
  refine le_trans ?_ ((le_abs_self _).trans (coord (z t).1 e i))
  cases e <;> norm_num [i,at_z,at_x,at_y] <;>
    have x := B (.inl 0) <;> have y := B (.inl 1) <;> have w := B (.inr 1) <;>
    norm_num at x y w <;> linarith

lemma schwarz (p u : Point) (e f : Edge) :
    |edgeAt p e ⋆₃ edgeAt u f| ≤ d p e * d u f := by
  unfold RealPhase.dist
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (RealPhase.sq_nonneg _),Real.sq_sqrt (RealPhase.sq_nonneg _)]
  apply sub_nonneg.mp
  convert! RealPhase.sq_nonneg (edgeAt p e ×₃ edgeAt u f) using 1
  simp [dot3,cross]
  ring

lemma force {r : ℝ} {x : State} (hr : 0<r) (sep : ∀ e,r ≤ d x.1 e) (p : Point) (e : Edge) :
    |cov p (m.drift x).2 e| ≤ 9*d p e/r^2 := by
  have ok : (m.body x.1).apart := by
    rw [← Triple.admissible, m.body_pair]
    exact fun f => (hr.trans_le (sep f)).ne'
  have f := m.actual_force ok x.2
  rw [PathForce.physical,m.body_pair,Prod.mk.eta,show m.G=1 by rfl,one_smul] at f
  have dp : 0 ≤ d p e := Real.sqrt_nonneg _
  have le (j : Edge) :
      |invCube x.1 j * col m p x.1 j e| ≤ |ExitPlane.coupling m e j| * (d p e/r^2) := by
    have hj := hr.trans_le (sep j)
    rw [invCube,col,abs_mul,abs_mul,abs_pow,abs_inv,abs_of_pos hj]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (schwarz p x.1 e j) (abs_nonneg _)) (by positivity))
    calc
      _ = |ExitPlane.coupling m e j| * (d p e/(d x.1 j)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left dp (by positivity)
        (pow_le_pow_left₀ hr.le (sep j) 2)) (abs_nonneg _)
  rw [f,ExitPlane.split]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (le .x) (le .y)) (le .z)).trans ?_))
  rw [mul_div_assoc]
  have dn := div_nonneg dp (sq_nonneg r)
  cases e <;> norm_num [ExitPlane.coupling,m,leftMass,rightMass] <;> linarith

theorem impulse (c : m.Motion I z) (init : z 0 = (q,v)) (ray : Ici 0 ⊆ I)
    (lim : Tendsto (fun t => (z t).2) atTop (𝓝 b)) (p : Point) (e : Edge) :
    |cov p b e - cov p v e| ≤ d p e/9 := by
  let L := (ExitColumn.project p e).toContinuousLinearMap
  change |L b - L v| ≤ _
  refine le_of_tendsto ((L.continuous.continuousAt.tendsto.comp lim).sub_const (L v)).abs ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have vel (u) (i : u ∈ Icc 0 t) :=
    (L.hasFDerivAt.comp_hasDerivAt u (c.second (ray i.1))).sub_const (L v)
  have major (u) (i : u ∈ Icc 0 t) :
      HasDerivAt (fun w => d p e/9 - (d p e/3)/(3+27*w)) (9*d p e/(3+27*u)^2) u := by
    have h : 0<3+27*u := by linarith [i.1]
    convert! ((hasDerivAt_const u (d p e/3)).div
      (((hasDerivAt_id' u).const_mul 27).const_add 3) h.ne').const_sub (d p e/9) using 1
    ring
  have bound (u) (i : u ∈ Ico 0 t) :
      ‖L (m.drift (z u)).2‖ ≤ 9*d p e/(3+27*u)^2 := by
    rw [Real.norm_eq_abs]
    exact force (by linarith [i.1]) (gap c init ray i.1) p e
  have g := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun u i => (vel u i).continuousAt.continuousWithinAt)
    (fun u i => (vel u (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (by simp [init]; linarith) (fun u i => (major u i).continuousAt.continuousWithinAt)
    (fun u i => (major u (Ico_subset_Icc_self i)).hasDerivWithinAt)
    bound (right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs] at g
  have dp : 0 ≤ d p e := Real.sqrt_nonneg _
  exact g.trans (sub_le_self _ (by positivity))

theorem speed_error (c : m.Motion I z) (init : z 0 = (q,v)) (ray : Ici 0 ⊆ I)
    (lim : Tendsto (fun t => (z t).2) atTop (𝓝 b)) (e : Edge) :
    |d b e - d v e| ≤ 1/9 := by
  have one (p u : Point) (h : |cov p p e - cov p u e| ≤ d p e/9) :
      d p e - d u e ≤ 1/9 := by
    have dp : 0 ≤ d p e := Real.sqrt_nonneg _
    have du : 0 ≤ d u e := Real.sqrt_nonneg _
    rcases dp.eq_or_lt with h0|hp
    · linarith
    have self : cov p p e = d p e ^ 2 := (Real.sq_sqrt (RealPhase.sq_nonneg _)).symm
    apply le_of_mul_le_mul_left _ hp
    unfold ExitPlane.cov at *
    linarith only [self,(abs_le.mp h).2,(le_abs_self _).trans (schwarz p u e e)]
  have k := impulse c init ray lim v e
  rw [abs_sub_comm] at k
  exact abs_sub_le_iff.mpr ⟨one b v (impulse c init ray lim b e),one v b k⟩

end
end Three.DoubleImpulse
