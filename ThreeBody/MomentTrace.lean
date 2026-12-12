module

public import ThreeBody.Equilateral

/-! # Recovering a direct launch from two derivatives of the moment of inertia -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Trace

/-- The measured moment of inertia about the center of mass. -/
def inertia (M : Masses) (q : ℝ → Bodies E) (t : ℝ) := M.spread (q t)
def slope (M : Masses) (q : ℝ → Bodies E) :=
  derivWithin (inertia M q) (Ici 0)
def curvature (M : Masses) (q : ℝ → Bodies E) :=
  derivWithin (slope M q) (Ici 0)

theorem first (H : Fall M T q v) :
    slope M q 0 = -2*M.inward (q 0) (v 0) :=
  H.starting_dilation.derivWithin (uniqueDiffWithinAt_Ici _)

/-- The Lagrange–Jacobi identity at an ordinary launch, with right
derivatives. No arbitrary extension to negative physical time is used. -/
theorem second (H : Fall M T q v) :
    curvature M q 0 = 4*M.energyOf (q 0) (v 0) + 2*M.binding (q 0) := by
  obtain ⟨W,hw,A⟩ := (Sundman.of_fall H).scalar
  have hg (s : ℝ) (hs : s ∈ Ioo 0 T) :=
    Sundman.ordinary_triangle M (H.rank s (Ioo_subset_Ico_self hs))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) := A.rate_deriv s hs (hg s hs)
  have hI : Ioo 0 T ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT H.time
  have hW : HasDerivWithinAt W (M.spread (v 0)/2) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      ((A.rate 0 (left_mem_Ico.mpr H.time)).mono Ioo_subset_Ico_self) hI ?_
    have hc : Continuous (fun z : Bodies E => M.spread z / 2) := by
      unfold Masses.spread Masses.relative
      fun_prop
    apply ((hc.tendsto _).comp H.velocities).congr'
    filter_upwards [hI] with s hs
    exact (hd s hs).deriv.symm
  let e := M.energyOf (q 0) (v 0)
  let r := fun s => 2*(W s + e*s)
  have hs0 : slope M q 0 = r 0 := by
    rw [first H]
    unfold r Masses.inward
    rw [hw]
    ring
  have hs : slope M q =ᶠ[𝓝[≥] 0] r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds H.time)] with s h₁ h₂
    rcases (show (0:ℝ) ≤ s from h₁).eq_or_lt with h|h
    · exact h ▸ hs0
    have hu : s ∈ Ioo 0 T := ⟨h,h₂⟩
    exact (A.size_deriv s hu (hg s hu)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 _ h₁)
  have hr : HasDerivWithinAt r (2*(M.spread (v 0)/2+e*1)) (Ici 0) 0 :=
    (hW.add ((hasDerivAt_id' (0:ℝ)).hasDerivWithinAt.const_mul e)).const_mul 2
  have hh := (hr.congr_of_eventuallyEq hs hs0).derivWithin (uniqueDiffWithinAt_Ici _)
  unfold curvature
  rw [hh]
  unfold e Masses.energyOf
  ring

/-- For the same initial placement, masses and center velocity, a pair
of exact scalar readings determines both the direct launch and its time
if it exists. There is no sign restriction on energy or initial dilation. -/
theorem direct_unique {q' v' : ℝ → Bodies E} {T' : ℝ}
    (H : Fall M T q v) (H' : Fall M T' q' v')
    (hQ : q 0 = q' 0) (hb : M.center (v 0) = M.center (v' 0))
    (h₁ : slope M q 0 = slope M q' 0)
    (h₂ : curvature M q 0 = curvature M q' 0) :
    T = T' ∧ v 0 = v' 0 := by
  rw [first H,first H',←hQ] at h₁
  rw [second H,second H',←hQ] at h₂
  have h : Collapse M (q 0) (M.center (v 0)) T (v 0) := ⟨rfl,q,v,H,rfl,rfl⟩
  have h' : Collapse M (q 0) (M.center (v 0)) T' (v' 0) :=
    ⟨hb.symm,q',v',H',hQ.symm,rfl⟩
  exact h.measure_unique h' (by linarith only [h₂]) (by linarith only [h₁])

end Trace

end ThreeBody
