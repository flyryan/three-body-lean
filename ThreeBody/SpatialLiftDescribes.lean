module

public import ThreeBody.SpatialLiftNecessary

/-! # The eleven scalar parameters carry the energy, angular momentum and full order-20 record -/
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

/-- The algebraic data include all normalized coefficients, the
two conserved quantities, and a witness for the labeled mass ratios. -/
structure Describes {t : ℝ} {x : Trial t} (j : x.View) (i : Data) : Prop where
  possible : Possible i
  units : ∃ R ℓ, ScaleFor i j.mass R ℓ
  signed : energy i=x.energy
  square : spin i=x.spin
  reads : ∀ n ≤ 20, Sweep.readings x.size t n=i.coefficient n

lemma recover (j : Sight M e D f t d) (H : MaximalFlight M P V D f)
    (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) :
    let i := snapshot M ℓ (instant M e f t) (jacobi M f t) (deriv (jacobi M f) t) d
    Possible i ∧ ScaleFor i M ‖jacobi M f t‖ ℓ ∧ energy i=e ∧ spin i=spinSquare M P V ∧
    ∀ n ≤ 20, Sweep.readings (inertiaAt M f) t n=i.coefficient n := by
  refine ⟨snapshot_possible _ _ _ hl hk j.radius_pos j.unit,⟨j.radius_pos,hl,rfl,rfl,rfl,rfl,
    hk,rfl,rfl⟩,(j.energy_scale hl).symm,?_,fun _ hn => observed j hk H (regular_launch H) hn⟩
  rw [j.spin_scale H]
  simp only [spin,snapshot]
  ring

theorem describe {x : Trial t} (j : x.View) : ∃ i, Describes j i := by
  obtain ⟨ℓ,hl,hk⟩ := positive_cube (show 0<9*gm j.mass/2 by have := gm_pos j.mass; positivity)
  obtain ⟨hp,hs,he,hu,hv⟩ := recover j.site j.valid hl hk
  refine ⟨_,hp,⟨_,_,hs⟩,he.trans j.energy_eq.symm,hu.trans j.spin_eq.symm,?_⟩
  rw [j.size_eq]
  exact hv

namespace Launch
variable (j : Launch i M R ℓ t Q V D f)

def trial : Trial t := ⟨M,Q,V,D,f,j.run.maximal,j.run.sight.here⟩

lemma hit : j.trial.hit := (labels_split f t).mpr (Or.inl j.run.sight.zero)

def view : j.trial.View where
  mass := M
  start := Q
  speed := V
  path := f
  ray := ray i
  cycle := Or.inl ⟨rfl,rfl,rfl,rfl⟩
  site := j.run.total.symm ▸ j.run.sight

lemma data : Describes j.view i := by
  refine ⟨j.allowed,⟨_,_,j.units⟩,j.run.total.symm,?_,fun _ hn => j.coefficient hn⟩
  change spin i=spinSquare M Q V
  rw [spinSquare,j.vector,j.allowed.angular_sq]

end Launch

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
