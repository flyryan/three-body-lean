module

public import ThreeBody.MomentTrace

/-! # When one scalar derivative determines the initial velocities and when it fails -/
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

/-- The direct launch has an observed right-hand derivative of order
one or two. Both are computed on the actual positions, at time zero. -/
def observed (readout : Masses → (ℝ → Bodies E) → ℝ → ℝ)
    (M : Masses) (Q : Bodies E) (b : E) (r : ℝ) (z : ℝ × Bodies E) :=
  M.center z.2 = b ∧ ∃ q v, Fall M z.1 q v ∧ q 0 = Q ∧ v 0 = z.2 ∧ readout M q 0 = r

variable {z : ℝ × Bodies E} {b : E} {r : ℝ}

theorem slope_iff :
    observed slope M Q b r z ↔ Collapse M Q b z.1 z.2 ∧ M.inward Q z.2 = -r/2 := by
  constructor
  · rintro ⟨hb,q,v,H,rfl,hv,h⟩
    rw [first H,hv] at h
    exact ⟨⟨hb,q,v,H,rfl,hv⟩,by linarith only [h]⟩
  rintro ⟨⟨hb,q,v,H,rfl,hv⟩,h⟩
  refine ⟨hb,q,v,H,rfl,hv,?_⟩
  rw [first H,hv]
  linarith only [h]

theorem curvature_iff :
    observed curvature M Q b r z ↔
      Collapse M Q b z.1 z.2 ∧ M.energyOf Q z.2 = (r-2*M.binding Q)/4 := by
  constructor
  · rintro ⟨hb,q,v,H,rfl,hv,h⟩
    rw [second H,hv] at h
    exact ⟨⟨hb,q,v,H,rfl,hv⟩,by linarith only [h]⟩
  rintro ⟨⟨hb,q,v,H,rfl,hv⟩,h⟩
  refine ⟨hb,q,v,H,rfl,hv,?_⟩
  rw [second H,hv]
  linarith only [h]

variable [ProperSpace E]

theorem by_slope (M : Masses) (hq : triangle Q) (b : E) (hr : r ≤ 0) :
    ∃! z, observed slope M Q b r z := by
  simp only [slope_iff]
  exact physical_dilation M hq b (show 0 ≤ -r/2 by linarith only [hr])

theorem by_curvature (M : Masses) (hq : triangle Q) (b : E) (hr : 2*M.binding Q ≤ r) :
    ∃! z, observed curvature M Q b r z := by
  simp only [curvature_iff]
  exact physical_energy M hq b (show 0 ≤ (r-2*M.binding Q)/4 by linarith only [hr])

/-- The threshold in the second-derivative theorem cannot be lowered,
even for one fixed triangle. The two launches differ in both velocity
and duration. -/
theorem below_threshold (M : Masses) (hq : triangle Q) (b : E) :
    ∃ r₀ < 2*M.binding Q, ∀ r ∈ Ioo r₀ (2*M.binding Q),
      ∃ t s V W, t < s ∧ V ≠ W ∧
        observed curvature M Q b r (t,V) ∧ observed curvature M Q b r (s,W) := by
  obtain ⟨e₀,he₀,h⟩ := physical_negative M hq b
  refine ⟨4*e₀+2*M.binding Q,by linarith only [he₀],fun x hx => ?_⟩
  have hm : (x-2*M.binding Q)/4 ∈ Ioo e₀ 0 :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨t,s,V,W,ht,hw,hv,hu,he,hf⟩ := h _ hm
  exact ⟨t,s,V,W,ht,hw,curvature_iff.mpr ⟨hv,he⟩,curvature_iff.mpr ⟨hu,hf⟩⟩

end Trace

end ThreeBody
