module

public import ThreeBody.SpatialAverageCompact

/-! # Limiting torque along a periodic position asymptote -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (turn Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

variable {X : Type} [TopologicalSpace X] {z : X} {u v h : X → E}

lemma secant_cont {a b : X → ℝ} (ha : ContinuousAt a z) (hb : ContinuousAt b z)
    (pa : 0 < a z) (pb : 0 < b z) : ContinuousAt (fun t => secant (a t) (b t)) z := by
  unfold secant
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact ne_of_gt (by change 0 < (a z+b z)*a z^3*b z^3;positivity)

lemma tidal_cont (M : Masses) (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (hh : ContinuousAt h z) (pv : 0 < ‖v z‖) (ph : 0 < ‖h z‖) :
    ContinuousAt (fun t => torque M (u t) (v t) (h t)) z := by
  exact ((continuousAt_const.mul (secant_cont hv.norm hh.norm pv ph)).mul
    ((hv.add hh).inner hu)).smul (bilinear hu hv)

lemma leading_cont (M : Masses) (W : E) : Continuous (leading M W) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hi : ContinuousAt (fun y : E => ⟪W,y⟫) x :=
    continuousAt_const.inner continuousAt_id
  exact ((continuousAt_const.mul hi).div_const (‖W‖^5)).smul
    (bilinear continuousAt_id continuousAt_const)

lemma substitute {X : ℝ → E} {v h : ℝ → E} (M : Masses)
    (hw : 0 < ‖W‖) (hf : Repeats f X) (hv : Tendsto v atTop (𝓝 (-W)))
    (hh : Tendsto h atTop (𝓝 (-W))) :
    Tendsto (fun t => torque M (pair (f t)) (v t) (h t) - leading M W (X t))
      atTop (𝓝 0) := by
  let F : (E × E × E) × E → E := fun z =>
    torque M (z.2+z.1.1) z.1.2.1 z.1.2.2 - leading M W z.2
  obtain ⟨T,hT,hp⟩ := hf.periodic
  have hs := compact_error (F:=F) (c:=(0:E))
    (hf.agrees.prodMk_nhds (hv.prodMk_nhds hh))
    (hp.compact_of_continuous hT.ne' hf.continuous)
  have hc : ∀ b, ContinuousAt F ((0,-W,-W),b) := by
    intro b
    apply ContinuousAt.sub
    · apply tidal_cont <;> first | fun_prop | simpa using hw
    · exact (leading_cont M W).continuousAt.comp continuousAt_snd
  have he : ∀ b, F ((0,-W,-W),b) = 0 := by
    simp [F,diagonal M _ hw]
  simpa only [F,add_sub_cancel] using hs hc he

end Tidal.Average

end ThreeBody.Space
