module

public import ThreeBody.SpatialOddTestOpposite

/-! # Choosing equal observation offsets on either side of a collision -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


lemma ordinary_both (H : Flight M e D f) (hs : s∈D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), s-r∈D ∧ Sundman.ordinary (f (s-r)) ∧
      s+r∈D ∧ Sundman.ordinary (f (s+r)) := by
  have hp : ∀ᶠ v in 𝓝[≠] s, v∈D ∧ Sundman.ordinary (f v) :=
    ((H.isOpen.eventually_mem hs).filter_mono nhdsWithin_le_nhds).and (H.laws _ hs).isolated
  have hn : Tendsto (fun r => s-r) (𝓝[>] (0:ℝ)) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_sub s
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (sub_lt_self _ hr).ne
  have hn' : Tendsto (fun r => s+r) (𝓝[>] (0:ℝ)) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_add s
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (lt_add_of_pos_right _ hr).ne'
  filter_upwards [hn.eventually hp,hn'.eventually hp] with r hr h'
  exact ⟨hr.1,hr.2,h'⟩

theorem observe (H : MaximalFlight M P V D f) (hs : s∈D) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ Q W Q' W' A B g h, Mirror.Window M D f s (M.energyOf P V) r Q W Q' W' A B g h := by
  filter_upwards [ordinary_both H.flight hs] with r hr
  obtain ⟨ha,hb,hc,hd⟩ := hr
  obtain ⟨F,k,K⟩ := spatial M P (-V) (regular_launch H)
  have rev (u : ℝ) (hu : u∈D) : -u∈F ∧ k (-u)=f u := by
    simpa using Burrau.flip_future (regular_launch K) K
      (show MaximalFlight M P (-(-V)) D f by simpa using H) hu
  obtain ⟨hx,hy⟩ := rev _ hc
  obtain ⟨A,g,L,he,_,_,hl⟩ := Fork.date H.flight ha hb
  obtain ⟨B,h,N,he',_,_,hn⟩ := Fork.date K.flight hx (by rwa [hy])
  rw [Burrau.flip_energy] at he'
  refine ⟨_,_,_,_,A,B,g,h,L,N,he,he',?_,?_⟩
  · intro u hu
    rw [add_sub_assoc] at hu ⊢
    exact hl _ hu
  intro u hu
  obtain ⟨hg,hk⟩ := rev _ hu
  rw [neg_sub,sub_eq_add_neg u] at hg hk
  obtain ⟨hm,hq⟩ := hn u hg
  exact ⟨hm,hq.trans hk⟩

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
