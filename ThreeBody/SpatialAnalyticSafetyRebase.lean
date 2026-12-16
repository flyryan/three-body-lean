module

public import ThreeBody.SpatialAnalyticSafetyProtect
public import ThreeBody.SpatialFixedDateFirst

/-! # Moving the initial state within the certified neighborhood -/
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


namespace Safety
open scoped ENNReal NNReal
variable {ρ : ℝ≥0} {C₀ ε : ℝ}
  {j : FormalMultilinearSeries ℝ ℝ ℝ} {R₀ : ℝ≥0∞}

/-- Restart a maximal flight on the ordinary interval just before
a collision, even when a finite triple-collapse endpoint is possible. -/
theorem rebase {X : Trial t} (hx : X.hit) (hs : 0<s)
    (ho : ∀ v∈Ico (t-s) t, v∈X.life ∧ Sundman.ordinary (X.path v)) :
    ∃ Y : Trial s, Y.mass=X.mass ∧ Dates.First Y ∧
      Y.energy=X.energy ∧ Y.spin=X.spin ∧
      total Y.mass Y.start Y.speed=total X.mass X.start X.speed ∧
      (X.life=univ → Y.life=univ) ∧ Parameters.signal Y=Parameters.signal X := by
  obtain ⟨hm,h₀⟩ := ho (t-s) ⟨le_rfl,sub_lt_self _ hs⟩
  obtain ⟨D,g,H,he,_,_,hf⟩ := Fork.date X.valid.flight hm h₀
  have hspin : total X.mass (X.path (t-s)) (deriv X.path (t-s))=
      total X.mass X.start X.speed := by
    have hv := spin_invariant X.valid.flight X.valid.flight.origin hm
      (regular_start X.valid) h₀
    rwa [X.valid.position,X.valid.velocity.deriv] at hv
  have ht : s+(t-s)∈X.life := by simpa using X.inside
  let Y : Trial s := ⟨X.mass,_,_,D,g,H,(hf _ ht).1⟩
  refine ⟨Y,rfl,⟨hs,?_,?_⟩,he,?_,hspin,?_,?_⟩
  · change ¬Sundman.ordinary (g s)
    rwa [(hf _ ht).2,show s+(t-s)=t by ring]
  · rintro v ⟨ha,hb⟩
    obtain ⟨hv,hg⟩ := ho (v+(t-s)) ⟨by linarith,by linarith⟩
    refine ⟨(hf _ hv).1,?_⟩
    change Sundman.ordinary (g v)
    rwa [(hf _ hv).2]
  · exact congrArg (fun x : E => ‖x‖^2) hspin
  · intro hl
    exact eq_univ_of_forall fun u => (hf u (by rw [hl]; exact mem_univ _)).1
  have heq : chart Y.size s =ᶠ[𝓝 0] chart X.size t := by
    filter_upwards [(cube_near t).eventually
      (X.valid.flight.isOpen.mem_nhds X.inside)] with u hu
    change X.mass.spread (g (s+u^3)) = X.mass.spread (X.path (t+u^3))
    have h₁ : s+u^3+(t-s)=t+u^3 := by ring
    rw [(hf _ (by rwa [h₁] : s+u^3+(t-s)∈X.life)).2,h₁]
  exact funext (term_eq heq)

theorem first {X : Trial t} (hx : X.hit)
    (hb : Window.Bounded (Parameters.signal X) ρ C₀)
    (hr : 0<ρ) (hc : 0<C₀) (he : 0<ε) (hp : ε≤X.size t)
    (hs : 0<s) (hw : s<(reach ρ C₀ ε:ℝ)^3) :
    ∃ Y : Trial s, Y.mass=X.mass ∧ Dates.First Y ∧
      Y.energy=X.energy ∧ Y.spin=X.spin ∧
      total Y.mass Y.start Y.speed=total X.mass X.start X.speed ∧
      (X.life=univ → Y.life=univ) ∧ Parameters.signal Y=Parameters.signal X :=
  rebase hx hs (neighborhood X hb hr hc he hp hw)

end Safety
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
