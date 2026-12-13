module

public import ThreeBody.SpaceReadChange

/-! # Proving that one collision is the only one throughout the interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

/-- A check involving the center and just the first coefficient. -/
structure Isolated (M : Masses) (e : ℝ) (i : Fin 3) (A : Sphere) : Prop where
  hit : Meter.root i A = 0
  left : 1/10 ≤ Meter.edge (i+1) A
  right : 1/10 ≤ Meter.edge (i+2) A
  trans : ‖sphereField M e A‖ ≤ 2 * ‖Meter.root i (sphereField M e A)‖
  nz : 0 < ‖Meter.root i (sphereField M e A)‖

variable {i : Fin 3}

lemma apart (H : Run M e z) (ht : |t| ≤ 12 * width M e)
    (h : 1/10 ≤ Meter.edge i (globe M e z 0)) :
    1/25 < Meter.edge i (globe M e z t) := by
  have he := Meter.edge_change i (globe_bound M e z 0) (globe_bound M e z t)
  rw [norm_sub_rev] at he
  linarith only [h,twelve_displacement H ht,(le_abs_self _).trans he]

lemma root_linear (A B : Sphere) (t : ℝ) (i : Fin 3) :
    Meter.root i (A - t • B) = Meter.root i A - t • Meter.root i B := by
  fin_cases i <;> rfl

theorem Isolated.departs (H : Run M e z) (ha : Isolated M e i (globe M e z 0))
    (ht : |t| ≤ 12 * width M e) :
    |t| * ‖Meter.root i (sphereField M e (globe M e z 0))‖/5 ≤
      ‖Meter.root i (globe M e z t)‖ := by
  have he := (Meter.root_change i _ _).trans (drift_error H ht)
  rw [root_linear,ha.hit,sub_zero,norm_sub_rev] at he
  have hh := norm_le_norm_sub_add (t • Meter.root i (sphereField M e (globe M e z 0)))
    (Meter.root i (globe M e z t))
  rw [norm_smul,Real.norm_eq_abs] at hh
  linarith only [he,hh,mul_le_mul_of_nonneg_right ha.trans (abs_nonneg t)]

theorem Isolated.volume (H : Run M e z) (ha : Isolated M e i (globe M e z 0))
    (ht : |t| ≤ 12 * width M e) (hne : t ≠ 0) :
    0 < vol (globe M e z t).1 := by
  rw [Meter.volume_product i]
  have hp := lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr hne) ha.nz) (by norm_num))
    (ha.departs H ht)
  exact mul_pos (mul_pos (pow_pos hp 2) (lt_trans (by norm_num) (apart H ht ha.left)))
    (lt_trans (by norm_num) (apart H ht ha.right))

theorem globe_regular (H : Run M e z) (t : ℝ) :
    Sundman.ordinary (orbit M e z (stamp (globe M e z t))) ↔
    0 < vol (unpack (globe M e z t)) := by
  rw [←H.globe_positions]
  change Sundman.ordinary (pos M (unpack (globe M e z t))) ↔ _
  rw [globe_eval,unpack_packed]
  exact (H.valid _).ordinary

theorem Isolated.only (H : Run M e z) (ha : Isolated M e i (globe M e z 0))
    (ht : |t| ≤ 12 * width M e) :
    Sundman.ordinary (orbit M e z (stamp (globe M e z t))) ↔ t ≠ 0 := by
  rw [globe_regular H,unpack,vol_smul]
  constructor
  · intro h he
    rw [he,Meter.volume_product i,Meter.edge,ha.hit,norm_zero] at h
    norm_num at h
  intro hn
  exact mul_pos (pow_pos (inv_pos.mpr (globe_positive _ _ _ _)) 6) (ha.volume H ht hn)

end Reading

end ThreeBody.Space
