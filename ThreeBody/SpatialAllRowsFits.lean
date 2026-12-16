module

public import ThreeBody.SpatialAllRowsEncoding

/-! # An exact test without a restriction on observed orders -/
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


open Program (input coefficient batch)
variable {J : ℕ → ℝ} {K : ℝ → ℝ → Prop}

/-- Any choice of measured orders, including a sparse or infinite set. -/
def Fits (J : ℕ → ℝ) (A : Set ℕ) (K : ℝ → ℝ → Prop) : Prop :=
  ∃ i, Possible i ∧ K (energy i) (spin i) ∧ ∀ n∈A, record i n=J n

/-- The physical statement includes the common first date and freedom
from all collisions between launch and that date. -/
def Produces (J : ℕ → ℝ) (A : Set ℕ) (K : ℝ → ℝ → Prop) (G t : ℝ) : Prop :=
  ∃ x : Trial t, x.mass.G=G ∧ 0<t ∧ x.hit ∧
    (∀ u ∈ Ico 0 t, u∈x.life ∧ Sundman.ordinary (x.path u)) ∧
    K x.energy x.spin ∧ ∀ m∈A, Sweep.readings x.size t m=J m

variable {A₀ : Set ℕ}

theorem of_measurements {x : Trial t} (hx : x.hit) (hk : K x.energy x.spin)
    (hr : ∀ m∈A₀, Sweep.readings x.size t m=J m) : Fits J A₀ K := by
  obtain ⟨i,h⟩ := encode hx
  exact ⟨i,h.possible,by rwa [h.signed,h.square],
    fun m hm => (h.reads m).symm.trans (hr m hm)⟩

theorem Fits.launch (h : Fits J A₀ K) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x : Trial t,
      x.mass=M ∧ 0<t ∧ x.hit ∧
      (∀ u ∈ Ico 0 t, u∈x.life ∧ Sundman.ordinary (x.path u)) ∧
      K x.energy x.spin ∧ ∀ m∈A₀, Sweep.readings x.size t m=J m := by
  obtain ⟨i,hi,hk,hj⟩ := h
  obtain ⟨M,R,ℓ,hg,_,hp⟩ := hi.provide hG
  refine ⟨M,hg,?_⟩
  filter_upwards [hp] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  refine ⟨j.trial,rfl,j.run.positive,j.hit,j.run.before,?_,?_⟩
  · rwa [←j.whole.signed,←j.whole.square]
  exact fun m hm => (j.whole.reads m).trans (hj m hm)

theorem Fits.produces (h : Fits J A₀ K) (hG : 0<G) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Produces J A₀ K G t := by
  obtain ⟨M,hg,hp⟩ := h.launch hG
  filter_upwards [hp] with t ht
  obtain ⟨x,hm,hx⟩ := ht
  exact ⟨x,by rw [hm,hg],hx⟩

theorem Produces.fits (h : Produces J A₀ K G t) : Fits J A₀ K := by
  obtain ⟨x,_,_,hx,_,hp,hr⟩ := h
  exact of_measurements hx hp hr

theorem all_orders (J : ℕ → ℝ) (A : Set ℕ) (K : ℝ → ℝ → Prop) (hG : 0<G) :
    Fits J A K ↔ ∀ᶠ t in 𝓝[>] (0:ℝ), Produces J A K G t := by
  refine ⟨fun h => h.produces hG,?_⟩
  intro h
  obtain ⟨_,k⟩ := h.exists
  exact k.fits

/-- A finite prefix can be computed by one batch at exactly the
requested order. -/
def Check (J : ℕ → ℝ) (n : ℕ) (K : ℝ → ℝ → Prop) : Prop :=
  ∃ i, Possible i ∧ K (energy i) (spin i) ∧ ∀ m ≤ n, batch (input i) n m=J m

theorem check_iff : Check J n K ↔ Fits J (Iic n) K := by
  constructor
  · rintro ⟨i,hi,hk,hj⟩
    exact ⟨i,hi,hk,fun m hm => (hi.batch hm).symm.trans (hj m hm)⟩
  rintro ⟨i,hi,hk,hj⟩
  exact ⟨i,hi,hk,fun m hm => (hi.batch hm).trans (hj m hm)⟩

theorem batch_criterion (J : ℕ → ℝ) (n : ℕ) (K : ℝ → ℝ → Prop) (hG : 0<G) :
    Check J n K ↔ ∀ᶠ t in 𝓝[>] (0:ℝ), Realized J n K G t := by
  exact check_iff.trans (all_orders J (Iic n) K hG)

theorem previous (hn : n≤20) : Check J n K ↔ Feasible J n K := by
  rw [batch_criterion _ _ _ (one_pos : (0:ℝ)<1),criterion _ _ hn one_pos]

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
