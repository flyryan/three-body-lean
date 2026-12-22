import PathForcePaths

/-! Analytic superposition of the physical force, including the ordinary six-coordinate map. -/
namespace Three.PathForce
noncomputable section
open RealPhase Filter Topology
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {t : Y} {f g : Y → Band X} {w : Y → C(X,ℝ)} {x y : Band X} {r : C(X,ℝ)}

def invrad (x : Band X) (e : Edge) := Ring.inverse (radius x e)

def together (m : Data) (v : Edge → Band X) : Band X := fun i =>
  -(coeff m .x i • v .x i + coeff m .y i • v .y i + coeff m .z i • v .z i)

def frac (x : Band X) (e : Edge) : Band X := fun i => invrad x e ^ 3 * side x e (axis i)

def force (m : Data) (x : Band X) : Band X := together m (frac x)

omit [CompactSpace X] in
theorem rad_inv (h : Safe x) (e : Edge) : radius x e * invrad x e = 1 :=
  Ring.mul_inverse_cancel _ ((ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    (fun s => (rad_pos h e s).ne'))

omit [CompactSpace X] in
theorem invrad_value (h : Safe x) (e : Edge) (s : X) :
    invrad x e s = (dist (view x s) e)⁻¹ := by
  rw [←radius_value]
  exact ImplicitAnalytic.value (fun a => (rad_pos h e a).ne') s

omit [CompactSpace X] in
theorem frac_value (h : Safe x) (e : Edge) (s : X) (i : Idx) :
    frac x e i s = component (view x s) e i := by
  simp only [frac, ContinuousMap.mul_apply, ContinuousMap.pow_apply, invrad_value h,
    side_value, component]

omit [CompactSpace X] in
theorem force_value (m : Data) (h : Safe x) (s : X) :
    view (force m x) s = A m (view x s) := by
  funext i
  simp only [A, view, force, together, ContinuousMap.neg_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, frac_value h]

theorem invrad_at (h : AnalyticAt ℝ f t) (a : Safe (f t)) (e : Edge) :
    AnalyticAt ℝ (fun u => invrad (f u) e) t :=
  (ImplicitAnalytic.reciprocal (fun s => (rad_pos a e s).ne')).comp_of_eq (rad_at h a e) rfl

theorem together_at (m : Data) {v : Y → Edge → Band X}
    (h : ∀ e i, AnalyticAt ℝ (fun u => v u e i) t) :
    AnalyticAt ℝ (fun u => together m (v u)) t := by
  apply build
  intro i
  have k (e : Edge) : AnalyticAt ℝ (fun u => coeff m e i • v u e i) t :=
    (show AnalyticAt ℝ (fun _ : Y => coeff m e i) t from analyticAt_const).smul (h e i)
  exact (((k .x).add (k .y)).add (k .z)).neg

theorem force_at (m : Data) (h : AnalyticAt ℝ f t) (a : Safe (f t)) :
    AnalyticAt ℝ (fun u => force m (f u)) t := by
  apply together_at
  intro e i
  exact ((invrad_at h a e).pow 3).mul (side_at h e (axis i))

theorem analytic (m : Data) {q : Point} (a : Apart q) : AnalyticAt ℝ (A m) q := by
  have h : AnalyticAt ℝ (fun u : Point => (promote u : Band Unit)) q :=
    promote_at analyticAt_id
  apply (observe (force_at m h (safe_promote a)) ()).congr
  filter_upwards [h.continuousAt.eventually (safe_open (safe_promote a))] with u hs
  rw [force_value m hs, view_promote]

end
end Three.PathForce
