module

public import ThreeBody.SpatialTwoDozenLaunch

/-! # Comparing masses, energies and the two hidden signs -/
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


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

abbrev Mark := ℝ × ℝ × ℝ × ℝ

def mark (X : Trial t) : Mark :=
  (X.energy,Parameters.signal X 4,Parameters.signal X 12,Parameters.signal X 13)

def extra (i : Data) : Mark := (energy i,i.Λ,i.c12,i.c13)

lemma Realizes.mark_eq (h : Realizes M i X) (hi : Possible i) : mark X=extra i := by
  rw [mark,h.energy,h.record,hi.low (by decide),hi.low (by decide),hi.low (by decide)]
  rfl

lemma same_mark (hx : X.mass=M) (hy : Y.mass=M) (hc : X.hit)
    (hh : Weighed.same M X Y) : mark X=mark Y := by
  subst M
  have K := Y.valid
  rw [hy] at K
  have h := ((Resolution.twenty_orbit X.valid K X.inside hc).mpr hh)
  have he : X.energy=Y.energy := by
    unfold Double.Trial.energy
    rw [hy]
    by_contra ha
    exact (Resolution.energy_test X.valid K X.inside h.1 hc
      (h.2.mono (by decide)) ha).2 (Resolution.extra_jet h.2)
  have hj : X.agrees Y 20 := by
    unfold Double.Trial.agrees Double.Trial.size
    rw [hy]
    exact h.2
  have hs (k : ℕ) (hk : k≤20) : Parameters.signal X k=Parameters.signal Y k :=
    (term_jet _ _ _ _ 20).mp hj _ hk
  rw [mark,mark,he,hs 4 (by decide),hs 12 (by decide),hs 13 (by decide)]

def Different (M : Masses) := M.m₁≠M.m₂ ∧ M.m₁≠M.m₃ ∧ M.m₂≠M.m₃

lemma unequal (h : Different M) (k : Fin 3) : (system M k).m₂≠(system M k).m₃ := by
  fin_cases k
  · exact h.2.2
  · exact h.2.1.symm
  exact h.1

lemma distinguish (h : Different M) : Function.Injective
    (fun k : Fin 3 => Channel.signature (system M k)) := by
  have h₀ : Channel.signature M≠Channel.signature (masses M) :=
    mt (Inertia.signature_cycle M).mp h.1
  have h₁ : Channel.signature M≠Channel.signature (masses (masses M)) :=
    mt (Inertia.signature_twice M).mp h.2.1
  have h₂ : Channel.signature (masses M)≠Channel.signature (masses (masses M)) :=
    mt (Inertia.signature_cycle (masses M)).mp h.2.2
  intro x y
  fin_cases x <;> fin_cases y
  all_goals first | exact fun _ => rfl | exact fun he => False.elim (h₀ he) |
    exact fun he => False.elim (h₁ he) | exact fun he => False.elim (h₂ he) |
    exact fun he => False.elim (h₀.symm he) | exact fun he => False.elim (h₁.symm he) |
    exact fun he => False.elim (h₂.symm he)

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
