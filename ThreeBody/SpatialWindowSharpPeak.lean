module

public import ThreeBody.SpatialWindowSharpTangent

/-! # The endpoint and center are attained as strict maxima -/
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


namespace Measurement
namespace Sharp

variable {p v : ℝ → ℝ}

theorem Curve.mirror (h : Curve p v a b c) :
    Curve (fun s => p (-s)) (fun s => -v (-s)) a (-b) c := by
  refine ⟨by simpa using h.start,by simp [h.slope],?_,?_⟩
  · have hf : HasDerivAt v c (-(0:ℝ)) := by simpa using h.acceleration
    simpa [Function.comp_def,Pi.neg_def] using (hf.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg).neg
  have ht : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).neg
  filter_upwards [ht.eventually h.near] with s hs
  simpa [Function.comp_def,Pi.neg_def] using hs.comp s (hasDerivAt_id' s).neg

theorem Curve.opposite (h : Curve p v a b c) :
    Curve (fun s => -p s) (fun s => -v s) (-a) (-b) (-c) :=
  ⟨by rw [h.start],by rw [h.slope],h.acceleration.neg,h.near.mono (fun _ hv => hv.neg)⟩

/-- The gap is greatest in absolute value at a unique time. -/
def Peak (p : ℝ → ℝ) (δ t : ℝ) : Prop :=
  t∈Dates 0 δ ∧ ∀ s ∈ Dates 0 δ, s≠t → |p s| < |p t|

structure Rises (p : ℝ → ℝ) (δ : ℝ) : Prop where
  far : 8*δ < p δ
  left : ∀ s ∈ Icc (-δ) 0, p s ≤ 0 ∧ |p s| ≤ 8*δ
  best : Peak p δ δ

theorem rising (h : Curve p v 0 8 4) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Rises p δ := by
  filter_upwards [h.increases (by norm_num),h.tangent (by norm_num),self_mem_nhdsWithin]
    with δ hm ht hd
  have hp : 0<δ := hd
  have hz : (0:ℝ)∈Icc (-δ) δ := ⟨by linarith,hp.le⟩
  have hu : δ∈Icc (-δ) δ := ⟨by linarith,le_rfl⟩
  have he : 8*δ < p δ := by simpa only [zero_add] using ht δ hu hp.ne'
  have hl (s : ℝ) (hs : s ∈ Icc (-δ) 0) : p s ≤ 0 ∧ |p s| ≤ 8*δ := by
    have h₁ : s ∈ Icc (-δ) δ := ⟨hs.1,hs.2.trans hp.le⟩
    have h₂ : p s ≤ 0 := (hm.monotoneOn h₁ hz hs.2).trans_eq h.start
    refine ⟨h₂,?_⟩
    rw [abs_of_nonpos h₂]
    by_cases h₀ : s=0
    · rw [h₀,h.start];linarith
    linarith only [ht s h₁ h₀,hs.1]
  refine ⟨he,hl,(dates _ _).mpr hu,?_⟩
  intro s hs hne
  rw [abs_of_pos (show 0 < p δ by linarith)]
  have hw := (dates _ _).mp hs
  rcases le_total s 0 with hn|hn
  · exact lt_of_le_of_lt (hl s ⟨hw.1,hn⟩).2 he
  rw [abs_of_nonneg (show 0≤p s from h.start.symm.trans_le (hm.monotoneOn hz hw hn))]
  exact hm hw hu (lt_of_le_of_ne hw.2 hne)

theorem centered (h : Curve p v 6 0 (-19/2)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Peak p δ 0 := by
  have hw : ∀ᶠ s in 𝓝 (0:ℝ), 0 < p s :=
    h.near.self_of_nhds.continuousAt.eventually (lt_mem_nhds (by rw [h.start]; norm_num))
  filter_upwards [h.opposite.tangent (by norm_num),on_window hw,self_mem_nhdsWithin]
    with δ ht hp hd
  refine ⟨center_mem (le_of_lt hd),?_⟩
  intro s hs hne
  have hy := (dates s δ).mp hs
  rw [abs_of_pos (hp s hy),h.start,abs_of_pos (by norm_num : (0:ℝ)<6)]
  linarith only [ht s hy hne]

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
