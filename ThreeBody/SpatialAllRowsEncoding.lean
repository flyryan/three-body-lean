module

public import ThreeBody.SpatialLiftCount
public import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical

/-! # A single physical description of the entire collision series -/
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

/-- A single definition of every coefficient. Batch evaluation shares
all work up to the requested order. -/
def record (i : Data) (n : ℕ) := coefficient (input i) n

/-- All coefficients belong to the same motion and the same data. -/
structure Encodes (x : Trial t) (i : Data) : Prop where
  possible : Possible i
  signed : energy i=x.energy
  square : spin i=x.spin
  reads : ∀ n, Sweep.readings x.size t n=record i n

theorem Launch.whole (j : Launch i M R ℓ t Q V D f) :
    Encodes j.trial i := by
  refine ⟨j.allowed,j.data.signed,j.data.square,fun n => ?_⟩
  exact (Program.physical j.run.sight j.units.cube j.run.maximal j.run.ordinary
    j.state (le_refl n)).symm

theorem describe_all {x : Trial t} (j : x.View) :
    ∃ i, Describes j i ∧ Encodes x i := by
  obtain ⟨ℓ,hl,hk⟩ := positive_cube (show 0<9*gm j.mass/2 by have := gm_pos j.mass; positivity)
  obtain ⟨hp,hs,he,hu,hv⟩ := recover j.site j.valid hl hk
  have hh := he.trans j.energy_eq.symm
  have ht := hu.trans j.spin_eq.symm
  refine ⟨_,⟨hp,⟨_,_,hs⟩,hh,ht,?_⟩,hp,hh,ht,?_⟩
  · rw [j.size_eq]
    exact hv
  rw [j.size_eq]
  intro n
  exact (Program.physical j.site hk j.valid (regular_launch j.valid) rfl (le_refl n)).symm

theorem encode {x : Trial t} (hx : x.hit) : ∃ i, Encodes x i := by
  obtain ⟨j⟩ := x.view hx
  obtain ⟨i,_,h⟩ := describe_all j
  exact ⟨i,h⟩

/-- The finite formulas through order twenty give the same answer as
the recurrence on all physically possible data. -/
theorem Possible.low (h : Possible i) (hn : n≤20) :
    record i n=i.coefficient n := by
  obtain ⟨M,R,ℓ,_,_,hp⟩ := h.provide (one_pos : (0:ℝ)<1)
  obtain ⟨t,Q,V,D,f,j⟩ := hp.exists
  exact Program.ledger j.run.sight j.units.cube j.run.maximal j.run.ordinary j.state hn

theorem Possible.batch {m : ℕ} (h : Possible i) (hm : n≤m) :
    Program.batch (input i) m n=record i n := by
  obtain ⟨M,R,ℓ,_,_,hp⟩ := h.provide (one_pos : (0:ℝ)<1)
  obtain ⟨t,Q,V,D,f,j⟩ := hp.exists
  exact (Program.physical j.run.sight j.units.cube j.run.maximal j.run.ordinary
    j.state hm).trans (j.whole.reads n)

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
