module

public import ThreeBody.ImpactTime
public import ThreeBody.ReleaseEnd

/-! # Local uniform control of the displacement estimate as the starting velocity varies -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E}

theorem ceiling_at (F : Gaps) (hq : triangle Z.1) :
    ContinuousAt (fun Y : State E => Brake.ceiling (initialRate F Y.1 Y.2)) Z := by
  have hx := (F.project_cont.comp continuous_fst).fst.continuousAt (x := Z)
  have hy := (F.project_cont.comp continuous_fst).snd.continuousAt (x := Z)
  have hv := (F.project_cont.comp continuous_snd).fst.continuousAt (x := Z)
  have hw := (F.project_cont.comp continuous_snd).snd.continuousAt (x := Z)
  have hr := (F.triangle_iff _).mpr hq
  have hi := (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub
    ((hx.inner (𝕜 := ℝ) hy).pow 2)).inv₀ hr.ne'
  have hl := hi.smul (((hy.norm.pow 2).smul hx).sub ((hx.inner (𝕜 := ℝ) hy).smul hy))
  have hm := hi.smul (((hx.norm.pow 2).smul hy).sub ((hx.inner (𝕜 := ℝ) hy).smul hx))
  exact (((hv.inner (𝕜 := ℝ) hl).abs).add (hw.inner (𝕜 := ℝ) hl).abs).add
    (hw.inner (𝕜 := ℝ) hm).abs

theorem allowance_at (M : Masses) (F : Gaps) (hq : triangle Z.1) (S : ℝ) :
    ContinuousAt (fun Y : State E => moveCap M F Y.1 Y.2 S) Z := by
  have hi := (ceiling_at F hq).add_const S⁻¹
  have hb : ContinuousAt (fun Y : State E => M.binding Y.1) Z :=
    (binding_at M hq).comp continuousAt_fst
  have hj : Continuous (fun Y : State E => M.relative Y.1 Y.2) := by unfold Masses.relative;fun_prop
  have hs : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative;fun_prop
  have ht : Continuous (M.center (E := E)) := by unfold Masses.center;fun_prop
  unfold moveCap kineticCap Brake.allowance Masses.energyOf cap
  fun_prop

lemma Arrival.end_close (H : Arrival M T q v) (hn : NoSpin M (q 0) (v 0))
    (hf : M.Represents F) (hu : t ∈ Ico 0 T) (hs : T ≤ S) {ε : ℝ} (he : 0 < ε)
    (hb : (T-t)*moveCap M F (q 0) (v 0) S < leastMass M * ε^2) :
    dist (q T) (q t) < ε := by
  exact lt_of_pow_lt_pow_left₀ 2 he.le
    (lt_of_mul_lt_mul_left ((H.straight_displacement hn hf hu hs).trans_lt hb) (least_pos M).le)

end ThreeBody.Release
