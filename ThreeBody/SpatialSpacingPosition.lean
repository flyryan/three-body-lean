module

public import ThreeBody.SpatialSpacingLaws

/-! # Velocities between two consecutive collision settings -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {c x : ℝ} {n : ℕ} (H : Curve φ)

def place (n : ℕ) (x : ℝ) := H.contact (n+1)+x*width H n

lemma distances (n : ℕ) (x : ℝ) :
    place H n x-H.contact (n+1) = x*width H n ∧
    H.contact n-place H n x = (1-x)*width H n := by
  unfold place width
  constructor <;> ring

lemma in_interval (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    place H n x ∈ Icc (H.contact (n+1)) (H.contact n) := by
  have h := distances H n x
  exact ⟨sub_nonneg.mp ((mul_nonneg hx.1 (positive_width H n).le).trans h.1.ge),
    sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hx.2) (positive_width H n).le).trans h.2.ge)⟩

lemma in_domain (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |place H n x| ≤ 1/100 := by
  have hh := in_interval H n hx
  exact abs_le.mpr ⟨(abs_le.mp (H.index (n+1)).1).1.trans hh.1,
    hh.2.trans (abs_le.mp (H.index n).1).2⟩

lemma margin_between (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    H.margin (place H n x) = min x (1-x)*width H n := by
  have hh := in_interval H n hx
  rw [H.between hh.1 hh.2,(distances H n x).1,(distances H n x).2]
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h (positive_width H n).le)]
  rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h (positive_width H n).le)]

lemma safe (n : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    H.tuned < place H n x ∧ place H n x ∉ H.spectrum := by
  have hh := Ioo_subset_Icc_self hx
  refine ⟨(H.above (n+1)).trans_le (in_interval H n hh).1,?_⟩
  intro hm
  have hz : H.margin (place H n x) = 0 := Metric.infDist_zero_of_mem hm
  rw [margin_between H n hh] at hz
  exact (mul_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (positive_width H n)).ne' hz

lemma converges {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => place H n (x n)) atTop (𝓝 H.tuned) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (H.accumulates.comp (tendsto_add_atTop_nat 1)) H.accumulates
    (fun n => (in_interval H n (hx n)).1) (fun n => (in_interval H n (hx n)).2)

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
