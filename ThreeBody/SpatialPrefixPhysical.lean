module

public import ThreeBody.SpatialPrefixTest

/-! # Every and only the predicted coefficients come from actual first or later collisions -/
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

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

/-- Record of a physical binary contact. The observation date may vary. -/
def Actual (J : Coeff) (n : ℕ) (x : ℝ) : Prop :=
  ∃ (t : ℝ) (X : Trial t), X.hit ∧
    (∀ m≤n, Sweep.readings X.size t m=J m) ∧ Sweep.readings X.size t 16=x

/-- Prescribe the constant of gravity and the delay to first collision. -/
def Initial (J : Coeff) (n : ℕ) (x G t : ℝ) : Prop :=
  ∃ X : Trial t, X.mass.G=G ∧ 0<t ∧ X.hit ∧
    (∀ u ∈ Ico 0 t, u∈X.life ∧ Sundman.ordinary (X.path u)) ∧
    (∀ m≤n, Sweep.readings X.size t m=J m) ∧ Sweep.readings X.size t 16=x

def Union (J : Coeff) (n : ℕ) (x : ℝ) : Prop :=
  ∃ u, segment J n u ∧ x∈Icc u.1 u.2

variable {x₀ : ℝ}

lemma Actual.member (hx : Actual J n x₀) (hl : 14≤n) (hu : n≤15) : Union J n x₀ := by
  obtain ⟨t,X,hX,hm,rfl⟩ := hx
  obtain ⟨v⟩ := X.view hX
  obtain ⟨i,hi⟩ := describe v
  refine ⟨ends n i,⟨i,⟨hl,hu,hi.possible,?_⟩,rfl⟩,?_⟩
  · exact fun m h => (hi.reads m (by omega)).symm.trans (hm m h)
  rw [hi.reads 16 (by decide)]
  exact contains hi.possible

lemma Union.starts (hu : Union J n x₀) (hg : 0<G) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Initial J n x₀ G t := by
  obtain ⟨_,⟨i,hi,rfl⟩,hx⟩ := hu
  obtain ⟨j,hj,he⟩ := fill hi hx
  obtain ⟨M,R,ℓ,hM,_,hs⟩ := hj.possible.provide hg
  filter_upwards [hs] with t ht
  obtain ⟨Q,V,D,f,k⟩ := ht
  refine ⟨k.trial,hM,k.run.positive,k.hit,k.run.before,?_,
    (k.data.reads 16 (by decide)).trans he⟩
  intro m hm
  exact (k.data.reads m (by have := hj.high;omega)).trans (hj.agrees m hm)

lemma Initial.actual (hx : Initial J n x₀ G t) : Actual J n x₀ := by
  obtain ⟨X,_,_,hX,_,hm,he⟩ := hx
  exact ⟨_,X,hX,hm,he⟩

/-- Exact range of the sixteenth coefficient. For every value in it,
every positive gravity is possible, at every sufficiently short delay
that may depend on that value. -/
theorem physical (hl : 14≤n) (hu : n≤15) (hg : 0<G) :
    (Actual J n x₀ ↔ Union J n x₀) ∧
    (Union J n x₀ ↔ ∀ᶠ t in 𝓝[>] (0:ℝ), Initial J n x₀ G t) := by
  have hm (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Initial J n x₀ G t) : Actual J n x₀ :=
    h.exists.choose_spec.actual
  exact ⟨⟨fun h => h.member hl hu,fun h => hm (h.starts hg)⟩,
    ⟨fun h => h.starts hg,fun h => (hm h).member hl hu⟩⟩

lemma finite_values (hl : 14≤n) (hu : n≤15) (hf : ¬Allows J n) :
    Turning.Limits (Actual J n) 240 := by
  obtain ⟨s,hs,h⟩ := segments (J:=J) (n:=n)
  refine ⟨s.image Prod.fst,Finset.card_image_le.trans hs,?_⟩
  intro x hx
  obtain ⟨u,he,hy⟩ := hx.member hl hu
  refine Finset.mem_image.mpr ⟨u,(h u).mpr he,?_⟩
  obtain ⟨i,hi,rfl⟩ := he
  have ht : ¬ Free n i := fun h => hf ⟨i,hi,h⟩
  simpa only [ends,ite_eq_right ht,mem_Icc,le_antisymm_iff] using hy

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
