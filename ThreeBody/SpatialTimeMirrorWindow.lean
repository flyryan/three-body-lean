module

public import ThreeBody.SpatialBurrauReverse
public import ThreeBody.SpatialFixedDateSharp
public import ThreeBody.SpatialRayShift

/-! # Two ordinary starts looking toward a common intermediate time -/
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


namespace Mirror
open Resolution

/-- Compare a motion with its reversal, starting the comparison at
ordinary configurations an equal time before and after the reference date.
A change of time origin avoids any assumption on the bodies at twice
the reference date. -/
structure Window (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) (s : ℝ)
    (e r : ℝ) (P V Q W : Triple3) (A B : Set ℝ) (g h : ℝ → Triple3) : Prop where
  first : MaximalFlight M P V A g
  second : MaximalFlight M Q W B h
  energy : M.energyOf P V=e
  energy' : M.energyOf Q W=e
  past : ∀ u, u+s-r∈D → u∈A ∧ g u=f (u+s-r)
  future : ∀ u, s+r-u∈D → u∈B ∧ h u=f (s+r-u)

lemma sides (H : Flight M e D f) (hs : s∈D) :
    ∃ r : ℝ, 0<r ∧ s-r∈D ∧ Sundman.ordinary (f (s-r)) ∧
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
  obtain ⟨r,h₀,⟨h₁,h₂⟩,h₃⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
    ((hn.eventually hp).and (hn'.eventually hp))).exists
  exact ⟨r,h₀,h₁,h₂,h₃⟩

theorem Window.exists (H : MaximalFlight M P V D f) (hs : s∈D) :
    ∃ r Q W Q' W' A B g h, Window M D f s (M.energyOf P V) r Q W Q' W' A B g h := by
  obtain ⟨r,_,ha,hb,hc,hd⟩ := sides H.flight hs
  obtain ⟨F,k,K⟩ := spatial M P (-V) (regular_launch H)
  have rev (u : ℝ) (hu : u∈D) : -u∈F ∧ k (-u)=f u := by
    simpa using Burrau.flip_future (regular_launch K) K
      (show MaximalFlight M P (-(-V)) D f by simpa using H) hu
  obtain ⟨hx,hy⟩ := rev _ hc
  obtain ⟨A,g,L,he,_,_,hl⟩ := Fork.date H.flight ha hb
  obtain ⟨B,h,N,he',_,_,hn⟩ := Fork.date K.flight hx (by rwa [hy])
  rw [Burrau.flip_energy] at he'
  refine ⟨r,_,_,_,_,A,B,g,h,L,N,he,he',?_,?_⟩
  · intro u hu
    rw [add_sub_assoc] at hu ⊢
    exact hl _ hu
  intro u hu
  obtain ⟨hg,hk⟩ := rev _ hu
  rw [neg_sub,sub_eq_add_neg u] at hg hk
  obtain ⟨hm,hq⟩ := hn u hg
  exact ⟨hm,hq.trans hk⟩

end Mirror
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
