module

public import ThreeBody.SpatialInfiniteProfile

/-! # A continuum of full orbits under one fixed set of collision measurements -/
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

namespace Continuum

variable {I₀ d₀ H₀ j₀ : ℝ} {L : E} {X : ℝ → Trial t}

/-- A continuum of pairwise inequivalent full histories. -/
structure Crowd (M : Masses) (I₀ d₀ H₀ : ℝ) (L : E) (X : ℝ → Trial t) : Prop where
  physical : ∀ r, Profile M I₀ d₀ H₀ L (X r)
  same : ∀ r s, (X r).agrees (X s) 15
  separate : ∀ r s, (X r).agrees (X s) 16 → r=s
  different : ∀ r s, (X r).same (X s) → r=s

/-- One vector, energy, size, slope, labeled mass triple, gravity
constant and first collision time for all the motions. The index set
has the cardinality of the real line, with no continuity asserted
for the indexing. Every order-16 record in this family is distinct. -/
theorem continuum (M : Masses) (hm : M.m₂=M.m₃) (hi : 0<I₀) (hj : 0<j₀)
    (d₀ H₀ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : ℝ → Trial t,
      Crowd M I₀ d₀ H₀ (!₂[0,-j₀,0] : E) X := by
  obtain ⟨i,R,ℓ,h,hs,hp,he,hv⟩ := tune M hm hi hj d₀ H₀
  obtain ⟨f,hf,hc,ht⟩ := common_time h.positive (P:=fun b t => ∃ X : Trial t, Fits i M b X)
    (fun _ hb => h.shoot hb)
  filter_upwards [ht] with t hu
  choose X hX using hu
  have ha (r s : ℝ) (h₁ : (X r).agrees (X s) 16) : r=s :=
    hf (h.distinct (hc r) (hc s) (hX r) (hX s) h₁)
  refine ⟨X,?_,fun r s => h.same15 (hX r) (hX s),ha,
    fun r s h => ha r s (h.all_orders _)⟩
  intro r
  have hp₀ := (hX r).1
  rw [hp,hs,he,hv] at hp₀
  exact hp₀

theorem Crowd.no_finite (h : Crowd M I₀ d₀ H₀ L X) (hn : n≤15) (r : ℝ) (k : ℕ) :
    ¬Counts.Covered (X r) n k := by
  classical
  rintro ⟨s,_,_,hc⟩
  have hr : ∀ v : ℝ, ∃ z : ↥s, z.val.same (X v) := by
    intro v
    obtain ⟨z,hz,he⟩ := hc (X v) ((h.same r v).mono hn)
    exact ⟨⟨z,hz⟩,he⟩
  choose f hf using hr
  have hi : Function.Injective f := by
    intro a b hab
    have hh := (hf a).all_orders 16
    rw [hab] at hh
    exact h.separate a b (hh.symm.trans ((hf b).all_orders _))
  exact _root_.Infinite.not_finite (Finite.of_injective f hi)

end Continuum
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
