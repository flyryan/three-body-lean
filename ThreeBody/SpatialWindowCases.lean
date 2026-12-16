module

public import ThreeBody.SpatialWindowTrio

/-! # Three physical alternatives and exact identification from one measurement -/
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

open Program.ProofBox (reached)
open Program.ProofBox.Cluster
open Program.ProofBox.Cluster.Trio
variable {keep : Bool} {u v w : Event t}

/-- All the observed bounds, including order-18 spacings, the physical
events and the exact measurement limit use the same three motions. -/
structure Three (keep : Bool) (G : ℝ) (u v w : Event t) : Prop where
  data : Record keep G u v w
  odd : Symmetric u ∧ Symmetric v ∧ Symmetric w
  nearest : ∀ᶠ s in 𝓝[≠] t,
    v.size s<u.size s ∧ u.size s<w.size s ∧ w.size s-u.size s<u.size s-v.size s
  rate : Tendsto (fun s => (w.size s-u.size s)/(s-t)^6) (𝓝[≠] t)
    (𝓝 (w.row 18-u.row 18))
  decision : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ε : ℝ,
    Enough (Dates t δ) {t+δ} (fun _ => ε) (predictions u v w) ∧
    (Identify (Dates t δ) (fun _ => ε) (predictions u v w) ↔
      2*ε < w.size (t+δ)-u.size (t+δ))

theorem three_cases (keep : Bool) (G : ℝ) (hG : 0<G) :
    ∃ M N L : Masses, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u v w : Event t,
      u.m=M ∧ v.m=N ∧ w.m=L ∧ Three keep G u v w := by
  have hx : ∃ x, Root keep x := by
    cases keep
    · exact SameSpin.exists_root
    exact SameEnergy.exists_root
  obtain ⟨_,j⟩ := hx
  obtain ⟨M,_,_,e₁,ha,fa⟩ := j.ready_a.produce hG
  obtain ⟨N,_,_,e₂,hb,fb⟩ := j.ready_b.produce hG
  obtain ⟨L,_,_,e₃,hc,fc⟩ := j.ready_c.produce hG
  refine ⟨M,N,L,?_⟩
  filter_upwards [fa,fb,fc] with t ht₂ ht₃ ht₄
  obtain ⟨u,rfl,hu⟩ := ht₂
  obtain ⟨v,rfl,hv⟩ := ht₃
  obtain ⟨w,rfl,hw⟩ := ht₄
  have h := j.record hu hv hw ⟨e₁,e₂,e₃⟩
    ⟨j.large_c hc,(j.large_a ha).1,(j.large_a ha).2,j.large_b hb⟩
  refine ⟨u,v,w,rfl,rfl,rfl,h,⟨hu.odd,hv.odd,hw.odd⟩,?_,?_,precision h hu.odd hv.odd hw.odd⟩
  · filter_upwards [h.strictly_ordered,smallest h] with s hs hs'
    exact ⟨hs.1,hs.2,hs'⟩
  apply Event.limit18
  rw [term_jet]
  exact fun i hi => ((term_jet _ _ _ _ _).mp h.second i hi).symm

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
