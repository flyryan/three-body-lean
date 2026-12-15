module

public import ThreeBody.SpatialKeplerTracking
public import ThreeBody.SpatialKeplerUnique

/-! # The binary asymptote is unique even if only position is specified -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {X Y : ℝ → E}

lemma Binary.sizes (h : Binary k X Y T) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ ‖X t‖ ∧ ‖X t‖ ≤ b := by
  have hx : Function.Periodic X T := fun t => (h.cycle t).1
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun t => (h.velocity t).continuousAt
  have hs := hx.compact_of_continuous h.duration.ne' hc
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := hs.exists_isMinOn (range_nonempty _) continuous_norm.continuousOn
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hs.exists_isMaxOn (range_nonempty _) continuous_norm.continuousOn
  exact ⟨_,_,h.clear r,fun t => ⟨hr (mem_range_self t),hs (mem_range_self t)⟩⟩

lemma Binary.annulus (h : Binary k X Y T)
    (hx : Tendsto (fun t => innerPos f t - X t) atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a ≤ ‖innerPos f t‖ ∧ ‖innerPos f t‖ ≤ b := by
  obtain ⟨a,b,ha,hh⟩ := h.sizes
  have hp : 0 < a/2 := by positivity
  refine ⟨_,b+a/2,hp,?_⟩
  have hz := hx.norm
  rw [norm_zero] at hz
  filter_upwards [hz.eventually (gt_mem_nhds hp)] with t ht
  have ht := abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt ht)
  constructor
  · linarith only [(hh t).1,ht.1]
  linarith only [(hh t).2,ht.2]

/-- A periodic, collision-free solution which agrees in relative
position to vanishing error. No rate, velocity or phase is prescribed. -/
def Asymptote (M : Masses) (f : ℝ → Triple3) (X Y : ℝ → E) : Prop :=
  (∃ T, Binary (gm M) X Y T) ∧ Tendsto (fun t => innerPos f t-X t) atTop (𝓝 0)

theorem Asymptote.unique {P Q : ℝ → E}
    (h : Asymptote M f X Y) (g : Asymptote M f P Q) : X = P ∧ Y = Q := by
  obtain ⟨⟨T,ht⟩,hx⟩ := h
  obtain ⟨⟨S,hs⟩,hp⟩ := g
  have hz : Tendsto (fun t => X t-P t) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_left,sub_zero] using hp.sub hx
  have he := periodic_unique (fun t => (ht.cycle t).1) (fun t => (hs.cycle t).1)
    ht.duration hs.duration hz
  subst P
  exact ⟨rfl,funext fun t => (ht.velocity t).unique (hs.velocity t)⟩

end Tidal.Scattering

end ThreeBody.Space
