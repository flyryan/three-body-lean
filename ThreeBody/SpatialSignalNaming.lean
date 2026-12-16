module

public import ThreeBody.SpatialSignalMeasured
public import ThreeBody.SpaceFlyoutCoulombImpactSeven

/-! # All six fixed assignments of masses, positions and velocities -/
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

/-- One fixed assignment of labels to the three bodies. -/
inductive Naming where
  | abc | bca | cab | acb | bac | cba
  deriving DecidableEq, Repr

namespace Naming

def body (k : Naming) (M : Masses) : Masses :=
  match k with
  | .abc => M
  | .bca => masses M
  | .cab => masses (masses M)
  | .acb => Relabel.reverse M
  | .bac => Relabel.reverse (masses M)
  | .cba => Relabel.reverse (masses (masses M))

def apply (k : Naming) (P : Triple3) : Triple3 :=
  match k with
  | .abc => P
  | .bca => labels P
  | .cab => labels (labels P)
  | .acb => Relabel.flip P
  | .bac => Relabel.flip (labels P)
  | .cba => Relabel.flip (labels (labels P))

def act (k : Naming) (f : ℝ → Triple3) := fun t => k.apply (f t)

lemma maximal (k : Naming) (H : MaximalFlight M P V D f) :
    MaximalFlight (k.body M) (k.apply P) (k.apply V) D (k.act f) := by
  cases k
  · exact H
  · exact cycle_maximal H
  · exact cycle_maximal (cycle_maximal H)
  · exact Transpose.maximal H
  · exact Transpose.maximal (cycle_maximal H)
  exact Transpose.maximal (cycle_maximal (cycle_maximal H))

lemma ordinary (k : Naming) (P : Triple3) :
    Sundman.ordinary (k.apply P) ↔ Sundman.ordinary P := by
  cases k <;> simp only [apply,Transpose.ordinary,Ejection.Cycle.ordinary]

lemma spread (k : Naming) (M : Masses) (P : Triple3) :
    (k.body M).spread (k.apply P) = M.spread P := by
  cases k <;> simp only [body,apply,Transpose.spread,Ejection.Cycle.spread]

lemma scaled (k : Naming) (s : ℝ) (P : Triple3) : k.apply (s • P) = s • k.apply P := by
  cases k <;> rfl

end Naming

theorem Renamed.permutation (h : Renamed N Q W g M P V f) :
    ∃ k : Naming, k.body N=M ∧ k.apply Q=P ∧ k.apply W=V ∧ k.act g=f := by
  rcases h with h|h
  · rcases h with ⟨l,u,v,w⟩|⟨l,u,v,w⟩|⟨l,u,v,w⟩
    · exact ⟨.abc,l.symm,u.symm,v.symm,w.symm⟩
    · exact ⟨.bca,l.symm,u.symm,v.symm,w.symm⟩
    exact ⟨.cab,l.symm,u.symm,v.symm,w.symm⟩
  rcases h with ⟨l,u,v,w⟩|⟨l,u,v,w⟩|⟨l,u,v,w⟩
  · exact ⟨.acb,congrArg Relabel.reverse l.symm,congrArg Relabel.flip u.symm,
      congrArg Relabel.flip v.symm,congrArg Transpose.swap w.symm⟩
  · exact ⟨.bac,congrArg Relabel.reverse l.symm,congrArg Relabel.flip u.symm,
      congrArg Relabel.flip v.symm,congrArg Transpose.swap w.symm⟩
  exact ⟨.cba,congrArg Relabel.reverse l.symm,congrArg Relabel.flip u.symm,
    congrArg Relabel.flip v.symm,congrArg Transpose.swap w.symm⟩

end ThreeBody.Space.Tidal.LongRange.Impact
