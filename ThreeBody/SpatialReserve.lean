module

public import ThreeBody.SpatialSpinGap

/-! # A rotational reserve which survives every binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def spinFloor (p : Phase) (x y : E) := reserve (angular p x y) x y

lemma inertia_pos (H : Run M e z) (t : ℝ) : 0 < inertia M (z t) := by
  have ht := (H.full t).1
  linarith only [(H.valid t).below,
    mul_pos (small_pos M) (pow_pos ht 2)]

theorem angular_constant (H : Run M e z) (ht : 0 ≤ t) (x y : E) :
    angular (z t) x y = angular (z 0) x y := by
  refine (H.pieces (t+1)).conserved (f := fun u => angular (z u) x y)
    ((angular_continuous x y).comp H.full.cont).continuousOn ?_ ⟨ht,by linarith⟩
  intro u _ hu
  obtain ⟨F,hf⟩ := M.exists_euler
  let τ := clock M e z
  let P := massColumns F (place M e z) (speed M e z)
  have h₁ : Sundman.ordinary (place M e z (τ u)) := by
    rw [(H.sync u).1]
    exact (H.valid u).ordinary.mpr hu
  have hg : (fun s => angular (z s) x y) =ᶠ[𝓝 u] spin P x y ∘ τ := by
    filter_upwards [(clear_open H.full.cont).mem_nhds hu] with s hs
    rw [←(H.valid s).angular_eq hs,←(H.sync s).1,←(H.sync s).2]
    exact M.angular_eq hf _ _ x y _
  have hd := (H.equations hf ⟨u,rfl⟩ h₁).angular x y
  simpa only [zero_mul] using
    (hd.comp u (H.clock_deriv u)).congr_of_eventuallyEq hg

theorem gap (H : Run M e z) (ht : 0 ≤ t) (hc : Clear z t) (x y : E) :
    radial (z t)^2 + 2*spinFloor (z 0) x y ≤
    inertia M (z t) * M.spread (vel M (z t)) := by
  rw [spinFloor,←angular_constant H ht,←(H.valid t).angular_eq hc,←(H.valid t).radial_eq hc]
  exact sundman M _ _ x y (inertia_pos H t)

lemma radial_rate (H : Run M e z) (hc : Clear z t) :
    HasDerivAt (fun s => radial (z s))
      ((M.spread (vel M (z t))/2+e)*tick M e (z t)) t := by
  have h := (H.reduced_rate hc).add ((H.clock_deriv t).const_mul e)
  rw [add_mul]
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  exact (sub_add_cancel _ _).symm

end Horizon

end ThreeBody.Space
