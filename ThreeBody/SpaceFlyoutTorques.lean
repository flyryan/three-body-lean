module

public import ThreeBody.SpaceFlyoutTurn
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # A torque bound through contact with no inner velocity division -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- Local extension using one-sided derivatives at a removable point. -/
lemma patch_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h g : ℝ → X} (hh : ContinuousAt h t) (hg : ContinuousAt g t)
    (hd : ∀ᶠ u in 𝓝[≠] t, HasDerivAt h (g u) u) : HasDerivAt h (g t) t := by
  let I := {u | HasDerivAt h (g u) u}
  have hi : DifferentiableOn ℝ h I :=
    fun _ hu => HasDerivAt.differentiableAt hu |>.differentiableWithinAt
  have he : Tendsto (deriv h) (𝓝[≠] t) (𝓝 (g t)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hd.mono fun _ hu => hu.deriv.symm)
  have ha := hasDerivWithinAt_Ici_of_tendsto_deriv hi hh.continuousWithinAt
    ((nhdsGT_le_nhdsNE t) hd) (he.mono_left (nhdsGT_le_nhdsNE t))
  have hb := hasDerivWithinAt_Iic_of_tendsto_deriv hi hh.continuousWithinAt
    ((nhdsLT_le_nhdsNE t) hd) (he.mono_left (nhdsLT_le_nhdsNE t))
  simpa using hb.union ha

lemma field_continuous (h : Physical M e f t) (hs : 0 < separation (f t)) :
    ContinuousAt (fun u => Bounds.field M (f u)) t := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hs
  have hc := h.cont
  exact ((Ejection.pull_at (hc.snd.fst.sub hc.fst) ha).sub
    (Ejection.pull_at (hc.snd.snd.sub hc.fst) hb)).const_smul (M.G*M.m₁)

/-- The instantaneous torque formula continues to hold at contact,
where the torque itself vanishes. -/
theorem turn_rate (H : Flight M e D f) (ht : t ∈ D) (hs : 0 < separation (f t)) :
    HasDerivAt (turn f) (moment (pair (f t)) (Bounds.field M (f t))) t := by
  have hi := H.laws _ ht
  by_cases ho : Sundman.ordinary (f t)
  · exact Bounds.spin_rate (hi.regular ho).2.1.hasDerivAt (hi.regular ho).2.2
  have hz : pair (f t) = 0 := by
    by_contra! hn
    exact ho (Ejection.outside_regular hs (norm_pos_iff.mpr hn))
  apply patch_rate (g:=fun u => moment (pair (f u)) (Bounds.field M (f u)))
    (turn_cont H ht hs)
  · have hv : ContinuousAt (fun u => ‖pair (f u)‖*‖Bounds.field M (f u)‖) t :=
      (pair_cont.continuousAt.comp hi.cont).norm.mul (field_continuous hi hs).norm
    have hm : moment (pair (f t)) (Bounds.field M (f t)) = 0 := by
      rw [hz]
      ext i
      fin_cases i <;> simp [moment]
    rw [ContinuousAt,hm]
    exact squeeze_zero_norm (fun _ => moment_le _ _)
      (by simpa only [hz,norm_zero,zero_mul] using hv.tendsto)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.near ht),hi.isolated] with u hu hv
  exact Bounds.spin_rate (hu.regular hv).2.1.hasDerivAt (hu.regular hv).2.2

lemma torque_bound (M : Masses) (hd : 0 < d) (hs : d ≤ separation P)
    (hb : innerRadius P ≤ B) :
    ‖moment (pair P) (Bounds.field M P)‖ ≤ 2*(M.G*M.m₁)*B^2/d^3 := by
  have h := mul_pos M.grav M.h₁
  obtain ⟨ha,hc⟩ := le_min_iff.mp hs
  have hf : ‖Bounds.field M P‖ ≤ 2*(M.G*M.m₁)*‖pair P‖/d^3 := by
    have hl := Newton.pull_lip hd hc ha
    rw [sub_sub_sub_cancel_right,←show pair P = P.2.2-P.2.1 from rfl,
      norm_sub_rev (pull _)] at hl
    rw [Bounds.field,norm_smul,Real.norm_of_nonneg h.le]
    exact (mul_le_mul_of_nonneg_left hl h.le).trans (by apply le_of_eq; ring)
  refine (moment_le _ _).trans ((mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans ?_)
  have hq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc
    _ = 2*(M.G*M.m₁)*‖pair P‖^2/d^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (mul_pos two_pos h).le) (by positivity)

end BoundedPair
end Tidal

end ThreeBody.Space
