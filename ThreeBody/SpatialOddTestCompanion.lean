module

public import ThreeBody.SpatialOddTestTwo
public import ThreeBody.SpatialAllRowsExtension

/-! # A symmetric companion preserving the mass list, energy and angular momentum vector -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


/-- Set the two projections to zero and compensate their kinetic
energy, preserving the transverse speed and total energy. -/
def companion (i : Data) : Data :=
  { i with p:=0, y:=0, V:=i.V-i.p^2, a:=i.a+9*i.I*i.p^2/(10*i.Λ) }

lemma compatible (hi : Possible i) : Possible (companion i) := by
  have hv := sub_nonneg.mpr hi.speed
  refine ⟨hi.size,hi.cusp,hi.single,hi.apart,hi.balance,hi.gravity,hi.cosine,?_,?_⟩
  · simpa [companion] using hv
  simpa [companion] using mul_nonneg (sub_nonneg.mpr hi.cosine) hv

lemma same_scale (h : ScaleFor i M R ℓ) : ScaleFor (companion i) M R ℓ :=
  ⟨h.far,h.close,h.weight,h.cusp,h.full,h.single,h.cube,h.shift,h.mix⟩

lemma active (hi : i.p^2 < i.V) : (companion i).p^2 < (companion i).V := by
  simpa [companion] using sub_pos.mpr hi

lemma same_energy (hi : Possible i) : energy (companion i)=energy i := by
  simp only [energy,companion]
  have := hi.cusp
  field_simp
  ring

lemma same_vector (i : Data) : angular (companion i)=angular i := by
  simp [angular,lateral,companion]

lemma symmetric (i : Data) (hn : n%2=1) : record (companion i) n=0 :=
  odd_zero _ rfl rfl hn

lemma same_low (hi : Possible i) :
    record (companion i) 0=record i 0 ∧ record (companion i) 4=record i 4 := by
  constructor <;>
    rw [(compatible hi).low (by decide),hi.low (by decide)] <;> rfl

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
