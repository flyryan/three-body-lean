module

public import ThreeBody.DriftingCenter

/-! # A bound on the motion before alignment at any energy, including a drifting center -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

def initialRate (F : Gaps) (Q V : Bodies E) :=
  (massColumns F (fun _ => Q) (fun _ => V)).tensor 0

def cap (F : Gaps) (Q V : Bodies E) (S : ℝ) := Brake.ceiling (initialRate F Q V) + S⁻¹

def kineticCap (M : Masses) (F : Gaps) (Q V : Bodies E) (S : ℝ) :=
  Brake.allowance (cap F Q V S) (M.spread Q) (M.relative Q V) (M.energyOf Q V) S

def moveCap (M : Masses) (F : Gaps) (Q V : Bodies E) (S : ℝ) :=
  2*kineticCap M F Q V S + M.total*‖M.center V‖^2*S

lemma cap_pos (F : Gaps) (Q V : Bodies E) (h : 0 < S) : 0 < cap F Q V S :=
  add_pos_of_nonneg_of_pos (Brake.ceiling_nonneg _) (inv_pos.mpr h)

lemma cap_gt (F : Gaps) (Q V : Bodies E) (h : 0 < S) :
    Brake.ceiling (initialRate F Q V) < cap F Q V S := lt_add_of_pos_right _ (inv_pos.mpr h)

namespace Stretch
variable (H : Stretch M T q v) (hn : NoSpin M (q 0) (v 0)) (hf : M.Represents F)
include H hn hf

theorem regularPart : Brake.RegularPart F.frame T (massColumns F q v) := by
  refine ⟨H.time,fun _ hu => H.columns hf hu,
    fun _ hu => (F.triangle_iff _).mpr (H.rank _ hu),?_⟩
  intro u hu x y
  rw [← Masses.angular_eq hf]
  exact (H.angular hu x y).trans (hn x y)

theorem expansion (ht : t ∈ Ico 0 T) (hS : 0 < S) :
    M.spread (q t) ≤ (1+cap F (q 0) (v 0) S*t)^2 * M.spread (q 0) := by
  rw [M.spread_eq hf,M.spread_eq hf]
  exact (H.regularPart hn hf).size (cap_pos F _ _ hS) (cap_gt F _ _ hS).le ht

lemma kinetic {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) (hab : a < b) (hs : b ≤ S) :
    M.spread (q b-q a) ≤ 2*(b-a)*kineticCap M F (q 0) (v 0) S := by
  have hp := (ha.trans_lt hab).trans_le hs
  have G := H.regularPart hn hf
  have hi := G.spent_bound ha hb hab (cap_pos F (q 0) (v 0) hp) (cap_gt F _ _ hp).le hs
  rw [M.spread_eq hf,subtract_columns,kineticCap,M.spread_eq hf,M.relative_eq hf,
    Masses.energyOf,M.spread_eq hf,M.binding_eq hf]
  exact (G.chord ha hb hab).trans (mul_le_mul_of_nonneg_left hi
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le)))

theorem displacement {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) (hab : a < b) (hs : b ≤ S) :
    leastMass M * ‖q b-q a‖^2 ≤ (b-a)*moveCap M F (q 0) (v 0) S := by
  have hm := speed_with_center M (q b-q a)
  rw [H.center_between ⟨ha,hab.trans hb⟩ ⟨ha.trans hab.le,hb⟩,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hm
  have hh := mul_le_mul_of_nonneg_left (show b-a ≤ S by linarith only [hs,ha])
    (mul_nonneg (mul_nonneg M.total_pos.le (sq_nonneg ‖M.center (v 0)‖)) (sub_nonneg.mpr hab.le))
  unfold moveCap
  linarith only [hh,hm,H.kinetic hn hf ha hb hab hs]

end Stretch

end ThreeBody.Release
