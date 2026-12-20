import ImpulseFinal

/-! The mass-dependent acceleration at unit coupling on the two consecutive edges. -/
namespace Three.PathForce
noncomputable section
open RealPhase Filter Topology

def axis : Idx → Fin 3 := Sum.elim id id

def coeff (m : Data) (e : Edge) : Idx → ℝ :=
  Sum.elim (fun _ => m.leftMass e) (fun _ => m.rightMass e)

def component (q : Point) (e : Edge) (i : Idx) :=
  (dist q e)⁻¹ ^ 3 * edgeAt q e (axis i)

def A (m : Data) (q : Point) : Point := fun i =>
  -(coeff m .x i * component q .x i + coeff m .y i * component q .y i +
    coeff m .z i * component q .z i)

theorem edge_add (q w : Point) (e : Edge) : edgeAt (q+w) e = edgeAt q e + edgeAt w e := by
  funext i
  cases e <;> simp only [at_z, Pi.add_apply, at_x, at_y]; abel

theorem edge_smul (k : ℝ) (q : Point) (e : Edge) : edgeAt (k • q) e = k • edgeAt q e := by
  funext i
  cases e <;> simp [at_z, at_x, at_y, mul_add]

theorem dist_smul (k : ℝ) (q : Point) (e : Edge) :
    dist (k • q) e = |k| * dist q e := by
  rw [RealPhase.dist, edge_smul, mul_dot, dot_mul, ← mul_assoc, ← sq, Real.sqrt_mul (_root_.sq_nonneg k),
      Real.sqrt_sq_eq_abs]
  rfl

theorem apart_smul {k : ℝ} (h : k ≠ 0) {q : Point} (a : Apart q) : Apart (k • q) := by
  intro e
  rw [dist_smul]
  exact mul_ne_zero (abs_ne_zero.mpr h) (a e)

theorem comp_smul (k : ℝ) (q : Point) (e : Edge) (i : Idx) :
    component (k • q) e i = ((|k|⁻¹)^3*k) * component q e i := by
  rw [component, dist_smul, edge_smul, Pi.smul_apply, smul_eq_mul, mul_inv,
      mul_pow, component]
  ring

theorem homogeneous (m : Data) (k : ℝ) (q : Point) :
    A m (k • q) = ((|k|⁻¹)^3*k) • A m q := by
  funext i
  simp only [A, comp_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem positive (m : Data) {k : ℝ} (hk : 0 < k) (q : Point) :
    A m (k • q) = (k⁻¹)^2 • A m q := by
  rw [homogeneous, abs_of_pos hk, show (k⁻¹)^3*k=(k⁻¹)^2 by field_simp]

theorem odd (m : Data) (q : Point) : A m (-q) = -A m q := by
  simpa using homogeneous m (-1) q

theorem physical (m : Data) (p : Triple) :
    (m.acceleration p).pair = m.G • A m p.pair := by
  funext i
  cases i <;> simp only [Pi.smul_apply, A, component, coeff, axis, Sum.elim_inl, Sum.elim_inr, id_eq,
    Data.leftMass, Data.rightMass, p.dist_x, p.dist_y, p.dist_z, p.ex, p.ey, p.ez] <;>
    simp only [Data.acceleration, Triple.pair, pack, Sum.elim_inl, Sum.elim_inr, Data.pull, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, inv_pow] <;> ring

end
end Three.PathForce
