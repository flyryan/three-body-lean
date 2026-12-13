module

public import ThreeBody.EscapeGuard

/-! # Exact differential inequalities underlying the initial speed test -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

namespace Reference
variable (H : Reference a b Y Q h T)
include H

lemma dwall (ht : t ∈ Icc 0 T) :
    HasDerivAt (wall a Y) (a t^2*thrust a b Y Q t) t := by
  convert! ((H.da _ ht).pow 2).add (((H.dY _ ht).pow 2).div_const 2) using 1
  norm_num [thrust,vx]
  by_cases he : a t = 0
  · simp [he]
  field_simp

lemma dheightFloor (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun r => floorD (Y r))
      (3*Y t*a t^2*Q t/(4*floorD (Y t))) t := by
  have hd : 1/4 + 3*Y t^2/4 ≠ 0 := by positivity
  convert! (((((H.dY _ ht).pow 2).const_mul 3).div_const 4).const_add (1/4)).sqrt hd using 1
  norm_num [floorD]
  ring

lemma direct_speed (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun r => Q r^2 - 8/floorD (Y r))
      (6*a t^2*Y t*Q t*(1/floorD (Y t)^3 - 1/sep (a t) (Y t)^3)) t := by
  have := H.pos _ ht
  have hd := floor_pos (Y t)
  convert! ((H.dQ _ ht).pow 2).sub
    ((hasDerivAt_const t (8:ℝ)).div (H.dheightFloor ht) hd.ne') using 1
  norm_num
  field_simp
  ring

end Reference

namespace Guard
variable (H : Guard a b Y Q h T)
include H

lemma dvx (ht : t ∈ Icc 0 T) :
    HasDerivAt (vx a b) (-(2/a t^2) - a t^4/sep (a t) (Y t)^3) t := by
  have ha := H.nonzero ht
  have := H.pos _ ht
  convert! ((H.db _ ht).const_mul 2).div (H.da _ ht) ha using 1
  rw [mul_assoc 2 (b t),← sq,H.shell ht]
  field_simp
  ring

lemma horizontal (ht : t ∈ Icc 0 T) : vx a b t ≤ 0 := by
  have h : vx a b t ≤ vx a b 0 := by
    apply decreasing ht.1
    intro r hr
    have hi := Icc_subset_Icc_right ht.2 hr
    have := H.pos _ hi
    exact ⟨_,H.dvx hi,sub_nonpos.mpr
      ((neg_nonpos.mpr (by positivity)).trans (by positivity))⟩
  simpa only [vx,H.b0,mul_zero,zero_div] using h

lemma base_upper (ht : t ∈ Icc 0 T) : a t^2 ≤ 1 := by
  have h₀ : a 0^2 = 1 := by rw [H.a0,one_pow]
  refine le_trans (b := a 0^2) ?_ h₀.le
  apply decreasing (f := fun r => a r^2) ht.1
  intro r hr
  have hi := Icc_subset_Icc_right ht.2 hr
  have ha := H.nonzero hi
  refine ⟨_,(H.da _ hi).pow 2,?_⟩
  have hd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a r)) (H.horizontal hi)
  unfold vx at hd
  norm_num
  convert! hd using 1
  field_simp

lemma dthrust (ht : t ∈ Icc 0 T) :
    HasDerivAt (thrust a b Y Q)
      (a t^2*(Q t^2 - 2/a t^4 - (a t^2+3*Y t^2)/sep (a t) (Y t)^3)) t := by
  have := H.nonzero ht
  have := H.pos _ ht
  convert! (H.dvx ht).add ((H.dY _ ht).mul (H.dQ _ ht)) using 1
  field_simp
  ring

end Guard

end ThreeBody.Release.Escape
