module

public import ThreeBody.SpatialLiftDescribes

/-! # An algebraic test for finite records of Newtonian binary collisions -/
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
variable {x y d A B w : E} {e ι : ℝ}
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

/-- The exact algebraic feasibility test. Use the entries up to `n` only.
Any additional test on energy and squared momentum may be imposed. -/
def Feasible (J : ℕ → ℝ) (n : ℕ) (P : ℝ → ℝ → Prop) : Prop :=
  ∃ i, Possible i ∧ P (energy i) (spin i) ∧ ∀ m ≤ n, i.coefficient m=J m

/-- A first binary collision after an ordinary launch, with prescribed
gravity and coefficients recorded on the signed cube-root clock. -/
def Realized (J : ℕ → ℝ) (n : ℕ) (P : ℝ → ℝ → Prop) (G t : ℝ) : Prop :=
  ∃ x : Trial t, x.mass.G=G ∧ 0<t ∧ x.hit ∧
    (∀ u ∈ Ico 0 t, u∈x.life ∧ Sundman.ordinary (x.path u)) ∧
    P x.energy x.spin ∧ ∀ m ≤ n, Sweep.readings x.size t m=J m

variable {J : ℕ → ℝ} {K : ℝ → ℝ → Prop}

theorem of_record (hn : n ≤ 20) {x : Trial t} (hx : x.hit)
    (hp : K x.energy x.spin) (hr : ∀ m ≤ n, Sweep.readings x.size t m=J m) :
    Feasible J n K := by
  obtain ⟨j⟩ := x.view hx
  obtain ⟨i,h⟩ := describe j
  refine ⟨i,h.possible,by rwa [h.signed,h.square],?_⟩
  intro m hm
  exact (h.reads m (hm.trans hn)).symm.trans (hr m hm)

/-- The same masses work for all sufficiently short times to first contact.
The coefficients may be arbitrary real numbers. -/
theorem Feasible.launch (h : Feasible J n K) (hG : 0<G) (hn : n ≤ 20) :
    ∃ M : Masses, M.G=G ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x : Trial t,
      x.mass=M ∧ 0<t ∧ x.hit ∧
      (∀ u ∈ Ico 0 t, u∈x.life ∧ Sundman.ordinary (x.path u)) ∧
      K x.energy x.spin ∧ ∀ m ≤ n, Sweep.readings x.size t m=J m := by
  obtain ⟨i,hi,hk,hj⟩ := h
  obtain ⟨M,R,ℓ,hg,_,hp⟩ := hi.provide hG
  refine ⟨M,hg,?_⟩
  filter_upwards [hp] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  refine ⟨j.trial,rfl,j.run.positive,j.hit,j.run.before,?_,?_⟩
  · rwa [←j.data.signed,←j.data.square]
  exact fun m hm => (j.data.reads m (hm.trans hn)).trans (hj m hm)

theorem criterion (J : ℕ → ℝ) (K : ℝ → ℝ → Prop) (hn : n ≤ 20) (hG : 0<G) :
    Feasible J n K ↔ ∀ᶠ t in 𝓝[>] (0:ℝ), Realized J n K G t := by
  constructor
  · intro h
    obtain ⟨M,hg,hp⟩ := h.launch hG hn
    filter_upwards [hp] with t ht
    obtain ⟨x,hm,hx⟩ := ht
    exact ⟨x,by rw [hm,hg],hx⟩
  intro h
  obtain ⟨t,x,_,_,hx,_,hp,hr⟩ := h.exists
  exact of_record hn hx hp hr

theorem exists_iff (J : ℕ → ℝ) (K : ℝ → ℝ → Prop) (hn : n ≤ 20) (hG : 0<G) :
    (∃ t, Realized J n K G t) ↔ Feasible J n K := by
  refine ⟨?_,fun h => ((criterion J K hn hG).mp h).exists⟩
  rintro ⟨t,x,_,_,hx,_,hp,hr⟩
  exact of_record hn hx hp hr

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
