module

public import ThreeBody.SpatialSideArithmetic

/-! # Inversion and square roots at positive distances -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

variable {a b c d : Trace} {m n : ℕ}

lemma Regular.ne (h : Regular (n+1) a) (ha : a 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), a t ≠ 0 := h.diff.self_of_nhds.continuousAt.eventually_ne ha

lemma Regular.inv_rate (h : Regular (n+1) a) (ha : a 0 ≠ 0) :
    Rate (fun t => (a t)⁻¹) (fun t => (-1)*deriv a t*((a t)⁻¹)^2) := by
  filter_upwards [h.diff,h.ne ha] with t ht hp
  rw [inv_pow,neg_one_mul,←div_eq_mul_inv]
  exact ht.hasDerivAt.inv hp

lemma Same.inv (h : Same n a b) (ha : a 0 ≠ 0) :
    Same n (fun t => (a t)⁻¹) (fun t => (b t)⁻¹) := by
  induction n generalizing a b with
  | zero => exact Same.zero (by rw [h.value])
  | succ n ih =>
    have hb : b 0 ≠ 0 := h.value ▸ ha
    exact ((h.shift.scale (-1)).mul (ih h.drop ha).sq).rise
      (by rw [h.value]) (h.left.inv_rate ha) (h.right.inv_rate hb)

lemma Regular.sqrt_rate (h : Regular (n+1) a) (ha : a 0 ≠ 0) :
    Rate (fun t => Real.sqrt (a t)) (fun t => deriv a t*(2*Real.sqrt (a t))⁻¹) := by
  filter_upwards [h.diff,h.ne ha] with t ht hp
  simpa only [div_eq_mul_inv] using ht.hasDerivAt.sqrt hp

lemma Same.root (h : Same n a b) (ha : 0 < a 0) :
    Same n (fun t => Real.sqrt (a t)) (fun t => Real.sqrt (b t)) := by
  induction n generalizing a b with
  | zero => exact Same.zero (by rw [h.value])
  | succ n ih =>
    have hb : 0 < b 0 := h.value ▸ ha
    have hh := ((ih h.drop ha).scale 2).inv (by positivity)
    exact (h.shift.mul hh).rise (by rw [h.value])
      (h.left.sqrt_rate ha.ne') (h.right.sqrt_rate hb.ne')

def factor (a : Trace) (t : ℝ) := (Real.sqrt (a t))⁻¹ ^ 3

lemma Same.gravity (h : Same n a b) (ha : 0 < a 0) : Same n (factor a) (factor b) :=
  ((h.root ha).inv (Real.sqrt_pos.mpr ha).ne').cube

end ThreeBody.Space.Sides
