module

public import LineSeal.WideNegConst
public import LineSeal.CoreNegConst
public import LineSeal.TipNegConst
public import LineSeal.WideDisc
public import LineSeal.CoreDisc
public import LineSeal.TipLinear
public import LineSeal.TipEndValue
public import LineSeal.TipSlope
public import LineSeal.TipQuad
public import LineSeal.TipUnitTerm
public import LineSeal.TipFreeTerm
public import LineSeal.TipLead
public import LineSeal.Inequality

@[expose] public section
namespace LineSeal
noncomputable section
open Pair

variable {r e t : ℝ}
local notation "R" => Pair.read r e

lemma read_four : R 4 = 4 := by
  change R (Pair.lit 4)=_
  rw [read_lit]
  norm_num

lemma read_six : R 6 = 6 := by
  change R (Pair.lit 6)=_
  rw [read_lit]
  norm_num

/-- The physical normalization requires positive width.
Even a zero width cannot accompany a zero eighth coefficient here. -/
theorem obstruct (h : Domain r e)
    (zones : (r+2)^2*e^2<1 ∨ 1<r^2*e^2)
    (s : (r+2)^2*e^2<1 → R normN < 0)
    (u : 0<R stepB)
    (a : 0 ≤ R wc+R wb*t+R wa*t^2)
    (b : R gd+R gj*t+R gf*t^2+R gk*t^3=0) : False := by
  have test : 0 < R negConst → 0 < R disc → False := by
    intro v j
    apply concave _ _ a
    · simpa only [negConst,read_neg] using v
    simpa only [disc,read_sub,read_mul,read_pow,read_four] using j
  rcases zones with z|z
  case inr =>
    have f:=h.wider z
    exact test f.wideNegConst f.wideDisc
  by_cases c : 3/7≤r
  · have f:=h.central z c
    exact test f.coreNegConst f.coreDisc
  have f:=h.small z (not_le.mp c)
  let d := -(6*r*R normN)
  have p : 0 < d := neg_pos.mpr (mul_neg_of_pos_of_neg (by have:=h.pos;positivity) (s z))
  rcases le_or_gt (d*|t|) (R stepB) with l|l
  · apply small_argument p _ _ (show 0 < R wb from f.tipSlope) a l
    · simpa only [linear,d,neg_neg,read_sub,read_mul,read_six,read_site] using f.tipLinear
    have w:=f.tipEndValue
    simp only [endValue,read_neg,read_pow,read_mul,read_six,read_site,read_add,read_sub] at w
    dsimp [d]
    convert w using 1
    ring
  apply large_argument u _ (show 0 < R gj from f.tipUnitTerm) _ _ l b
  · simpa only [quad, read_neg] using f.tipQuad
  · simpa only [freeTerm, read_neg] using f.tipFreeTerm
  have w:=f.tipLead
  simp only [lead,read_neg,read_pow,read_mul,read_six,read_site,read_add] at w
  dsimp [d]
  convert w using 1
  ring

end

end LineSeal
