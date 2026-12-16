module

public import ThreeBody.SpatialMagicPhysical

/-! # The two systems have distinct mass proportions even without labels -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

lemma lightest (hw : 1 < Axial.weight M) : M.m₁ < M.m₂ ∧ M.m₁ < M.m₃ := by
  have ha := M.h₁
  have hb := M.h₂
  have hc := M.h₃
  have hd := add_pos hb hc
  rw [Axial.weight,ratioOf,share,left,right] at hw
  field_simp at hw
  constructor
  · apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [hw,mul_pos ha hb]
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith only [hw,mul_pos ha hc]

lemma Curve.second_weight (h : Curve r s v q) (hu : r<2) :
    1 < v*(q*(s/4)) := by
  have hr := h.pos
  have hv := h.left
  have hp := sub_pos.mpr h.bigger
  have hs : 0<r^2+r+4 := by positivity
  have hv' : 3/4 < v := by
    have ha := h.split_right.2
    rw [div_lt_iff₀ (by positivity),one_mul,h.a,split,div_mul_eq_mul_div] at ha
    have ht : 2/3 < 4*r/(r^2+r+4) := by
      rw [lt_div_iff₀ hs]
      linarith only [mul_pos hp (show 0<4-r by linarith only [hu])]
    have hl := ht.trans ha
    by_contra! h₀
    linarith only [hl,mul_le_mul_of_nonneg_left h₀ hv.le,h₀]
  have ht : 1-v^3 < 2*v*(1-v^2) := by
    have hh : 0 < v^2+v-1 := by
      linarith only [hv',mul_lt_mul_of_pos_right hv' hv]
    linarith only [mul_pos (sub_pos.mpr h.small) hh]
  have hb : 2*(r-1)^2 < r := by
    linarith only [mul_pos (sub_pos.mpr hu) (show 0 < 2*r-1 by linarith only [hp])]
  have hl : (1-v^3)*(r^2+r+4)<v*(r-1) := by
    apply lt_of_mul_lt_mul_right _ hr.le
    calc
      _ < 2*v*(1-v^2)*(r^2+r+4)*r := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht hs) hr
      _ = 2*v*(r-1)^3 := by linear_combination 2*v*h.deficit
      _ < _ := by linarith only [mul_lt_mul_of_pos_left hb (mul_pos hv hp)]
  rw [h.a,split,h.c,ratio,←h.b]
  have he := h.margin
  field_simp
  linarith only [hl]

lemma Twins.order (h : Twins r s v q M N) (hu : r<2) :
    1 < Axial.weight N ∧ 1 < Axial.weight M := by
  have hN : 1 < Axial.weight N := by
    rw [h.scaled_weight,Axial.weight,h.ratio₁,show share M=s/4 by linear_combination h.share₁/4]
    exact h.second_weight hu
  refine ⟨hN,lt_trans hN ?_⟩
  rw [h.scaled_weight]
  exact mul_lt_of_lt_one_left (Axial.weight_pos M) h.small

lemma largest (h : 1 < Axial.weight N) (k : Naming) : ratioOf (k.body N) ≤ ratioOf N := by
  obtain ⟨ha,hb⟩ := lightest h
  have hm : N.m₁ ≤ (k.body N).m₁ := by
    cases k <;> first | exact ha.le | exact hb.le | exact le_rfl
  have ht : (k.body N).total=N.total := by
    cases k <;> simp only [Naming.body,Congruence.Transpose.total,Ejection.Cycle.total]
  have hh := mul_le_mul_of_nonneg_right hm (add_pos one_pos (ratio_pos (k.body N))).le
  rw [mass_ratio,ht,←mass_ratio N] at hh
  exact le_of_add_le_add_left (le_of_mul_le_mul_left hh N.h₁)

/-- No assignment of labels and no common mass multiplier matches even
the three masses. Gravity is absent from this comparison. -/
def DifferentMasses (M N : Masses) : Prop :=
  ∀ (k : Naming) (a : ℝ), 0<a →
    ¬(M.m₁=a*(k.body N).m₁ ∧ M.m₂=a*(k.body N).m₂ ∧ M.m₃=a*(k.body N).m₃)

theorem Twins.mass_proportions (h : Twins r s v q M N) (hu : r<2) : DifferentMasses M N := by
  rintro k c hc ⟨ha,hb,hd⟩
  have hh : ratioOf M=ratioOf (k.body N) := by
    rw [ratioOf,ratioOf,ha,hb,hd,←mul_add,mul_div_mul_left _ _ hc.ne']
  exact h.different.not_ge (hh.trans_le (largest (h.order hu).1 k))

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
