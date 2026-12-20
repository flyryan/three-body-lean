import ScaleRayPath
import ScaleRayKinetic

/-! Angular momentum fixes the transverse velocity while the radial quadratic splits on an open family. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
namespace Path
variable (R : Path) (m : Data) (p : Snapshot) (s : ℝ)


def budget (w : Snapshot) (x y : ℝ) :=
  y^2 * m.kinetic p.2 +
  (y * m.potential w.1 - y^2 * m.potential p.1) * (R.d x * (R.v x)^2)⁻¹

def marked (R : Path) (s : ℝ) (w : Snapshot) :=
  times3 (R.d s*R.v s)⁻¹ w.2

def slope (w : Snapshot) (_ _ : ℝ) :=
  -moment m w.1 (R.marked s w) / m.kinetic w.1

def room (w : Snapshot) (x y : ℝ) :=
  (R.budget m p w x y - m.kinetic (R.marked s w)) / m.kinetic w.1

theorem budget_coeff (w : Snapshot) : Coeff (R.budget m p w) := by
  have h := (R.r.mul (R.s.pow 2)).inv (fun x hx => mul_pos (R.hd x hx)
    (pow_pos (R.hv x hx) _))
  have d := Coeff.right Regular.param
  have b := Coeff.right (Regular.param.pow 2)
  exact (b.mul (.const _)).add
    (((d.mul (.const _)).sub (b.mul (.const _))).mul (.left h))

theorem slope_coeff (w : Snapshot) : Coeff (R.slope m s w) := .const _

theorem room_coeff (w : Snapshot) : Coeff (R.room m p s w) := by
  unfold room
  simp only [div_eq_mul_inv]
  exact ((R.budget_coeff m p w).sub (.const _)).mul (.const _)

theorem high (w : Snapshot) (n : p.2.pair ≠ 0) (h : w.1.apart) :
    ∀ᶠ y : ℝ in atTop, ∀ᶠ x : ℝ in atTop, 0 < R.room m p s w x y := by
  have a : Tendsto (fun y : ℝ => y ^ 2 * m.kinetic p.2) atTop atTop :=
    (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).atTop_mul_const (kin_pos m p.2 n)
  filter_upwards [a.eventually (eventually_gt_atTop (m.kinetic (R.marked s w)))] with y k
  have c : Tendsto (fun x => R.budget m p w x y) atTop (𝓝 (y^2 * m.kinetic p.2)) := by
    simpa only [budget,mul_zero,add_zero] using
      ((R.weak.const_mul (y * m.potential w.1 - y^2 * m.potential p.1)).const_add
        (y^2 * m.kinetic p.2))
  filter_upwards [c.eventually (lt_mem_nhds k)] with x e
  exact div_pos (sub_pos.mpr e) (kin_apart m h)

theorem split {ι : Type} [Finite ι] (w : ι → Snapshot) (n : p.2.pair ≠ 0)
    (h : ∀ i, (w i).1.apart) :
    ∀ᶠ y in atTop, ∀ᶠ x in atTop, SplitAt (fun i => R.slope m s (w i))
      (fun i => R.room m p s (w i)) x y := by
  have u : ∀ᶠ y : ℝ in atTop, ∀ i, ∀ᶠ x : ℝ in atTop, 0 < R.room m p s (w i) x y :=
    eventually_all.mpr (fun i => R.high m p s (w i) n (h i))
  filter_upwards [u] with y k
  filter_upwards [eventually_all.mpr k] with x l
  exact fun i => two_real _ (l i)

end Path

end
end Three.ScaleRay
