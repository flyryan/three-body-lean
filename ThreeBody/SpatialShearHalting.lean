module

public import ThreeBody.SpatialShearDecision

/-! # Fixed-integral decision problems for finite and infinite time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


namespace Program
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos read)
open LongRange (shocks)
variable {c₀ : Code} {n j : ℕ}

def Hit (j : ℕ) (c : Code) : Prop :=
  ∃ D f, FlightAt j c D f ∧ (shocks f).Nonempty

def Repeats (j : ℕ) (c : Code) : Prop :=
  ∃ D f, FlightAt j c D f ∧ (shocks f).Infinite

def Free (j : ℕ) (c : Code) : Prop :=
  ∃ D f, FlightAt j c D f ∧ ∀ t ≥ 0, Sundman.ordinary (f t)

lemma reductions (hj : 1 ≤ j) (hk : j ≤ 2) (c : Code) :
    (Hit j c ↔ ¬ (eval c 0).Dom) ∧
    (Repeats j c ↔ ¬ (eval c 0).Dom) ∧
    (Free j c ↔ (eval c 0).Dom) := by
  obtain ⟨D,f,H⟩ := exists_flight j c
  have h := physical hj hk H
  refine ⟨⟨?_,fun a => ⟨D,f,H,h.2.2.2.2.1.mpr a⟩⟩,
    ⟨?_,fun a => ⟨D,f,H,h.2.2.2.1.mpr a⟩⟩,
    ⟨?_,fun a => ⟨D,f,H,h.2.2.2.2.2.2.mpr a⟩⟩⟩
  · rintro ⟨_,_,g,hg⟩
    exact (physical hj hk g).2.2.2.2.1.mp hg
  · rintro ⟨_,_,g,hg⟩
    exact (physical hj hk g).2.2.2.1.mp hg
  rintro ⟨_,_,g,hg⟩
  exact (physical hj hk g).2.2.2.2.2.2.mp hg

theorem limits (hj : 1 ≤ j) (hk : j ≤ 2) :
    ¬ REPred (Hit j) ∧ ¬ REPred (Repeats j) ∧
      REPred (Free j) ∧ ¬ ComputablePred (Free j) :=
  ⟨fun h => ComputablePred.halting_problem_not_re 0
    (h.of_eq fun c => (reductions hj hk c).1),
   fun h => ComputablePred.halting_problem_not_re 0
    (h.of_eq fun c => (reductions hj hk c).2.1),
   (ComputablePred.halting_problem_re 0).of_eq fun c => (reductions hj hk c).2.2.symm,
   fun h => ComputablePred.halting_problem 0
    (h.of_eq fun c => (reductions hj hk c).2.2)⟩

theorem no_classifier (hj : 1 ≤ j) (hk : j ≤ 2) (hT : 0 ≤ T) :
    ¬ ∃ test : Code → Bool, Computable test ∧
      ∀ c D f, FlightAt j c D f →
        (test c = true ↔ ∃ t ∈ Ioo T (T+13), lengthAt f t = 0) := by
  rintro ⟨test,ht,h⟩
  have hp : ComputablePred (fun c => test c = true) :=
    ⟨inferInstance,by simpa using ht⟩
  apply ComputablePred.halting_problem_not_re 0
  apply hp.to_re.of_eq
  intro c
  obtain ⟨D,f,H⟩ := exists_flight j c
  exact (h c D f H).trans ((physical hj hk H).2.2.2.2.2.1 T hT)

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
