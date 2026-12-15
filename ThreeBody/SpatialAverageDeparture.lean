module

public import ThreeBody.SpatialAverageSpatial
public import ThreeBody.SpaceFlyoutSlopeLevel

/-! # Immediate departure from the plane and an unattained lower bound -/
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
open BoundedPair (Outcome lengthAt)
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}

/-- The outer displacement leaves the original plane immediately.
This is a statement about positions at positive times. -/
theorem exits (g : Exact M e h Q V D f)
    (hv : 0 < ⟪moment (pair Q) (Flyout.offset M Q),Flyout.offset M V⟫) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      0 < ⟪moment (pair Q) (Flyout.offset M Q),jacobi M f t⟫ := by
  let z := moment (pair Q) (Flyout.offset M Q)
  let P := fun t => ⟪z,jacobi M f t⟫
  have hD : HasDerivAt P ⟪z,Flyout.offset M V⟫ 0 := by
    simpa only [inner_zero_left,add_zero] using!
      (hasDerivAt_const (0:ℝ) z).inner ℝ (Flyout.offset_deriv M g.motion.velocity)
  have hp : P 0 = 0 := by
    unfold P z jacobi
    rw [g.motion.position,(moment_perp _ _).2]
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < P t := by
    filter_upwards [(hD.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
      (lt_mem_nhds hv),self_mem_nhdsWithin] with t ht h
    have ht' : 0 < t := h
    rwa [slope_def_field,hp,sub_zero,sub_zero,lt_div_iff₀ ht',zero_mul] at ht
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp he

theorem closer (g : Exact M e h Q V D f) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t > T, (∀ᶠ s in 𝓝[≠] t, lengthAt f t < lengthAt f s) ∧
      0 < lengthAt f t ∧ lengthAt f t < ε := by
  obtain ⟨C,_,hc⟩ := g.minima
  have hl : Tendsto (fun t : ℝ => C/t^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds he))
  obtain ⟨t,h₀,ht,hp,hk⟩ := hc (max T (max 0 S))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp h₀
  obtain ⟨hd,hs⟩ := max_lt_iff.mp hb
  exact ⟨t,ha,ht,hp,lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr hk) (hS _ hs.le)⟩

def clearances (f : ℝ → Triple3) (T : ℝ) := lengthAt f '' Ici T

theorem infimum (g : Exact M e h Q V D f) (ht : 0 ≤ T) :
    IsGLB (clearances f T) 0 ∧ 0 ∉ clearances f T := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact norm_nonneg _
  · intro b hb
    by_contra! hp
    obtain ⟨t,hh,_,_,hl⟩ := closer g T hp
    exact hl.not_ge (hb ⟨t,hh.le,rfl⟩)
  · rintro ⟨t,h,hz⟩
    exact (g.bounded t (ht.trans h)).1.ne' hz

end Tidal.Average

end ThreeBody.Space
