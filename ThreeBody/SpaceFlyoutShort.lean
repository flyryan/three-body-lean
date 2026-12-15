module

public import ThreeBody.SpaceFlyoutRecognition

/-! # A bounded pair in every negative-energy configuration -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- Nearest of the two distances from the proposed escaping mass. -/
def separation (P : Triple3) := min ‖P.2.1-P.1‖ ‖P.2.2-P.1‖

def weight (M : Masses) :=
  M.G*M.m₁*M.m₂ + M.G*M.m₂*M.m₃ + M.G*M.m₁*M.m₃

def scale (M : Masses) (e : ℝ) := weight M / (-e)

/-- The length bound is allowed to be conservative. -/
structure Short (M : Masses) (e L : ℝ) : Prop where
  pos : 0 < L
  holds : weight M/L ≤ -e

lemma weight_pos (M : Masses) : 0 < weight M := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold weight
  positivity

lemma short_of_negative (M : Masses) (he : e < 0) : Short M e (scale M e) := by
  have h := weight_pos M
  have hl := div_pos h (neg_pos.mpr he)
  refine ⟨hl,le_of_eq ?_⟩
  rw [scale,div_div_eq_mul_div,mul_div_cancel_left₀ _ h.ne']

lemma Short.negative (h : Short M e L) : e < 0 := by
  have hp := (div_pos (weight_pos M) h.pos).trans_le h.holds
  linarith

lemma kinetic_nonneg (M : Masses) (Z : Triple3) : 0 ≤ M.spread Z := by
  have := M.total_pos
  have := M.h₁
  have := M.h₂
  have := M.h₃
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  positivity

lemma Short.excludes (h : Short M e L) (hs : L < separation P)
    (hi : L < innerRadius P) (Z : Triple3) : e < M.energyOf P Z := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hs
  have hu : M.binding P < weight M/L := by
    rw [Masses.binding,weight,add_div,add_div]
    exact add_lt_add (add_lt_add (div_lt_div_of_pos_left (by positivity) h.pos hb)
      (div_lt_div_of_pos_left (by positivity) h.pos hi))
      (div_lt_div_of_pos_left (by positivity) h.pos hc)
  rw [Masses.energyOf]
  linarith only [hu,h.holds,kinetic_nonneg M Z]

/-- At a collision the conclusion follows from the positions alone.
Energy need only be read on the ordinary part of the trajectory. -/
lemma Short.small (h : Short M e L) (H : Physical M e f t)
    (hs : L < separation (f t)) : innerRadius (f t) ≤ L := by
  by_contra! hi
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hs
  have ho : Sundman.ordinary (f t) := (ordinary_edges _).mpr
    ⟨norm_pos_iff.mp (h.pos.trans hb),norm_pos_iff.mp (h.pos.trans hi),
      norm_pos_iff.mp (by rw [norm_sub_rev]; exact h.pos.trans hc)⟩
  exact (h.excludes hs hi (deriv f t)).ne (H.regular ho).1.symm

lemma separation_continuous : Continuous separation :=
  (continuous_snd.fst.sub continuous_fst).norm.min (continuous_snd.snd.sub continuous_fst).norm

end Ejection
end Tidal

end ThreeBody.Space
