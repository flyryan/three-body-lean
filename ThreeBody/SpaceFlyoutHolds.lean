module

public import ThreeBody.SpaceFlyoutConfinement

/-! # Closing the comparison through every later encounter -/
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
/-- This comparison remains valid on intervals containing binary contacts. -/
theorem Opening.holds (i : Opening M e L f T) (H : Flight M e D f)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) : innerRadius (f t) < L := by
  obtain ⟨v,hv,he⟩ := i.start.speed
  apply sub_pos.mp
  apply Bounds.Arc.strict_prefix (q := fun u => L - innerRadius (f u)) ht
    (sub_nonneg.mpr i.short.le)
  · exact fun u hu => continuousAt_const.sub
      (pair_cont.continuousAt.comp (H.laws u (hd hu)).cont).norm
  intro u hu hb
  have hd' := (Icc_subset_Icc_right hu.2).trans hd
  have hr (s : ℝ) (hs : s ∈ Icc T u) : innerRadius (f s) ≤ L := sub_nonneg.mp (hb s hs)
  have h := (comparison H i.pos hd' hr).forward i.start hv he.le hu.1 Subset.rfl
  exact sub_pos.mpr (i.tighter (H.laws u (hd hu)) (lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg i.start.far (mul_nonneg hv.le (sub_nonneg.mpr hu.1))) h.1)
    (he.ge.trans h.2.2) (hr u ⟨hu.1,le_rfl⟩))

lemma Opening.forward (i : Opening M e L f T) (H : Flight M e D f)
    (hv : 0 < v) (he : v^2 = Ejection.reserve (Detection.gravity M)
      (clearance M L f) (radialSpeed M f) T) (ht : T ≤ t) (hd : Icc T t ⊆ D) :
    clearance M L f T + v*(t-T) ≤ clearance M L f t ∧ v < radialSpeed M f t ∧
      v^2 ≤ Ejection.reserve (Detection.gravity M) (clearance M L f) (radialSpeed M f) t :=
  (comparison H i.pos hd fun _ hu => (i.holds H hu.1
    ((Icc_subset_Icc_right hu.2).trans hd)).le).forward i.start hv he.le ht Subset.rfl

lemma Opening.unbounded (i : Opening M e L f T) (H : Journey M e D f)
    (ht : T ∈ D) : ¬ BddAbove D := by
  intro hb
  obtain ⟨x,hx⟩ := H.endpt hb
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.isOpen.mem_nhds ht) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi T)))).exists
  have hh : T < sSup D := lt_of_lt_of_le h₁ (le_csSup hb h₂)
  have hz : Tendsto (fun u => separation (f u)) (𝓝[<] (sSup D)) (𝓝 0) := by
    simpa only [Function.comp_def,separation,diag,sub_self,norm_zero,min_self] using
      ((Ejection.separation_continuous.tendsto _).comp hx)
  obtain ⟨s,hs,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hh)).and
    (hz.eventually (gt_mem_nhds i.start.far))).exists
  obtain ⟨r,hr,hsr⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨T,ht⟩) hs.2
  have hd := H.interval.Icc_subset ht hr (show s ∈ Icc T r from ⟨hs.1.le,hsr.le⟩)
  obtain ⟨v,hv,he⟩ := i.start.speed
  have hi := H.interval.Icc_subset ht hd
  have hm := (i.forward H.toFlight hv he hs.1.le hi).1
  have hf := below M (i.holds H.toFlight hs.1.le hi).le
  exact hn.not_ge (((le_add_of_nonneg_right (mul_nonneg hv.le
    (sub_nonneg.mpr hs.1.le))).trans hm).trans hf)

end BoundedPair
end Tidal

end ThreeBody.Space
