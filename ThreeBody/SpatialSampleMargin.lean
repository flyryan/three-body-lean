module

public import ThreeBody.SpatialSamplePairs

/-! # One common measurement window for every candidate -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

lemma suffice (hx : r₀.compatible X) (h : Decides X r₀ m) :
    ∃ c : ℝ, 0<c ∧ Margin X r₀ m c := by
  classical
  obtain ⟨F,_,hf,hr⟩ := enough hx
  obtain ⟨Z,hz,_⟩ := hr _ ⟨rfl,hx,fun _ _ => rfl⟩
  have : Nonempty ↥F := ⟨⟨Z,hz⟩⟩
  have hh (a : ↥F × ↥F) := near_pair (hf _ a.1.property) (hf _ a.2.property) m
  choose d hd hw using hh
  obtain ⟨r,_,hl⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  have hi : ∀ᶠ s in 𝓝[≠] t, ∀ i : ↥F, s∈i.val.life :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (i.val.valid.flight.isOpen.mem_nhds i.val.inside)
  refine ⟨d r,hd r,?_⟩
  filter_upwards [hi,eventually_all.mpr hw] with s h₁ h₂
  have sample (Y : Trial t) (hy : fits r₀ X Y) :
      ∃ i : ↥F, i.val.same Y ∧ s∈Y.life ∧ i.val.size s=Y.size s := by
    obtain ⟨i,hj,hk⟩ := hr _ hy
    have ha := weaker (hf i hj).1 hy.1 hk
    exact ⟨⟨i,hj⟩,ha,Resolve.at_sample ha (h₁ ⟨i,hj⟩)⟩
  have alive (Y) (hy : fits r₀ X Y) : s∈Y.life := (sample Y hy).choose_spec.2.1
  refine ⟨alive,?_⟩
  intro Y W hy hw
  constructor
  · intro hgap
    obtain ⟨i,hi,_,he⟩ := sample Y hy
    obtain ⟨j,hj,_,hu⟩ := sample W hw
    rw [←he,←hu] at hgap
    have hb := h₂ (i,j) (hgap.trans (mul_le_mul_of_nonneg_right (hl _ (Finset.mem_univ _))
      (Real.rpow_nonneg (abs_nonneg _) _)))
    exact h Y W hy hw ((hi.all_orders m).symm.trans (hb.trans (hj.all_orders m)))
  intro hsame
  have he : Y.size s=W.size s := SameOrbit.size (weaker hy.1 hw.1 hsame) (alive Y hy)
  rw [he,sub_self,abs_zero]
  exact mul_nonneg (hd r).le (Real.rpow_nonneg (abs_nonneg _) _)

lemma necessary (h : Margin X r₀ m c) (hc : 0<c) : Decides X r₀ m := by
  intro Y Z hy hz hd
  obtain ⟨s,⟨_,hh⟩,hv,hs⟩ := (h.and
    (((Resolve.vanish hd).eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin)).exists
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from hs))
  exact (hh _ _ hy hz).mp ((div_lt_iff₀ (Real.rpow_pos_of_pos hp _)).mp hv).le

theorem equivalent (hx : r₀.compatible X) :
    (∃ c : ℝ, 0<c ∧ Margin X r₀ m c) ↔ Decides X r₀ m :=
  ⟨fun ⟨_,hc,h⟩ => necessary h hc,suffice hx⟩

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
