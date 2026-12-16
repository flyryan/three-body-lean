module

public import ThreeBody.SpatialSparseBranches

/-! # Detecting the collision from orders zero, three and four -/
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


namespace Sparse

open Counts Turning
variable {J : Coeff} {j : Data} {X Y Z : Trial t}
open Lift.Prefix Continuum

/-- The order-one and order-two terms vanish in the slowed clock,
including at ordinary times. Thus the three observed coefficients of
orders zero, three and four already detect a binary collision. -/
lemma low_terms (h : RecordAt p t) : term (chart p t) 1=0 ∧ term (chart p t) 2=0 := by
  have h₁ : deriv (chart p t) 0=0 := by simpa using h.velocity.self_of_nhds
  have h₂ : HasDerivAt (deriv (chart p t)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h₀ : Tendsto (fun u : ℝ => u) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hm := ((tendsto_const_nhds (x:=(6:ℝ))).mul h₀).mul h.impulse_limit
    rw [mul_zero,zero_mul] at hm
    apply hm.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.velocity,self_mem_nhdsWithin] with u hu hn
    simp only [zero_add,h₁,sub_zero,smul_eq_mul,hu]
    have he : u≠0 := hn
    field_simp
  exact ⟨by rw [term,iteratedDeriv_one,h₁,zero_div],
    by rw [term,show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,h₂.deriv,zero_div]⟩

def meets (A : Finset ℕ) (X Y : Trial t) : Prop :=
  ∀ k∈A, Sweep.readings X.size t k=Sweep.readings Y.size t k

lemma detected (hx : X.hit) (h : meets nine X Y) : Y.hit := by
  have u := low_terms (recordAt X.valid (regular_launch X.valid) X.inside)
  have v := low_terms (recordAt Y.valid (regular_launch Y.valid) Y.inside)
  have hj : X.agrees Y 4 := by
    apply (term_jet _ _ _ _ _).mpr
    intro k hk
    interval_cases k
    · exact h 0 (by decide +kernel)
    · exact u.1.trans v.1.symm
    · exact u.2.trans v.2.symm
    · exact h 3 (by decide +kernel)
    exact h 4 (by decide +kernel)
  exact hj.hit le_rfl hx

lemma nine_small {m : ℕ} (h : m∈nine) : m≤16 := by
  simp only [nine,Resolve.eight,Finset.mem_insert,Finset.mem_singleton] at h
  omega

/-- A matching physical motion gives one of the algebraic tags. -/
def witnesses (J : Coeff) (X : Trial t) (k : Tag) :=
  ∃ (v : X.View) (i : Data), Describes v i ∧ Input J i ∧ tag i=k

lemma witness (hx : X.hit) (h : meets nine X Y) :
    ∃ k, witnesses (Sweep.readings X.size t) Y k := by
  obtain ⟨v⟩ := Y.view (detected hx h)
  obtain ⟨i,hi⟩ := describe v
  refine ⟨_,v,i,hi,(input_iff hi.possible).mpr ?_,rfl⟩
  intro k hk
  exact (hi.reads _ (by have := nine_small hk;omega)).symm.trans (h k hk).symm

end Sparse
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
