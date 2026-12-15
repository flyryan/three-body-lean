module

public import ThreeBody.SpaceFlyoutCoulombOnlyPair

/-! # Executable recurrence search over all three possible labels -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection.Cycle (labels masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}
open Ejection
open Enclosures hiding Point point
variable {p : Problem}
open Ejection.Cycle (energy)

def rotateData (P : Search.Positions) : Search.Positions := (P.2.1,P.2.2,P.1)

def relabel (p : Problem) : Problem :=
  ⟨p.b,p.c,p.a,p.g,rotateData p.X,rotateData p.V⟩

lemma relabel_valid (hp : p.Valid) : (relabel p).Valid :=
  ⟨hp.2.1,hp.2.2.1,hp.1,hp.2.2.2.1,hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2,hp.2.2.2.2.1⟩

lemma relabel_flight (hp : p.Valid) (H : p.Flight hp D f) :
    (relabel p).Flight (relabel_valid hp) D (Ejection.Cycle.next f) :=
  cycle_maximal H

def Nonnegative (p : Problem) (hp : p.Valid) : Prop :=
  0 ≤ (p.system hp).physical.energyOf (Search.realize p.X) (Search.realize p.V)

lemma Nonnegative.relabel {hp : p.Valid} (he : Nonnegative p hp) :
    Nonnegative (relabel p) (relabel_valid hp) := by
  change 0 ≤ (masses (p.system hp).physical).energyOf
    (labels (Search.realize p.X)) (labels (Search.realize p.V))
  rwa [Ejection.Cycle.energy]

/-- Check exact symmetry before attempting to certify escape. -/
def testPair (p : Problem) (n : ℕ) :=
  recurrent p && Enclosures.Partition.search p n

def testAll (p : Problem) (n : ℕ) :=
  testPair p n || testPair (relabel p) n || testPair (relabel (relabel p)) n

def possible (p : Problem) :=
  recurrent p || recurrent (relabel p) || recurrent (relabel (relabel p))

lemma pair_some : testPair p n = true ↔ classify p n = some true := by
  simp only [testPair,classify]
  split <;> simp_all

theorem pair_iff (hp : p.Valid) (H : p.Flight hp D f) (he : Nonnegative p hp) :
    (∃ n, testPair p n = true) ↔ Returns D f := by
  simp only [pair_some]
  rw [classify_iff hp H]
  constructor
  · rintro ⟨ha,hc⟩
    change Contacts f at hc
    exact (hc.and_eventually (eventually_ge_atTop (0:ℝ))).mono fun _ h =>
      ⟨complete_future H ha.1 h.2,h.1⟩
  exact fun h => ⟨h.outcome H he,h.contacts⟩

theorem test_iff (hp : p.Valid) (H : p.Flight hp D f) (he : Nonnegative p hp) :
    (∃ n, testAll p n = true) ↔ Collisions D f := by
  simp only [testAll,Bool.or_eq_true,or_assoc,exists_or]
  rw [collisions_split,pair_iff hp H he,pair_iff _ (relabel_flight hp H) he.relabel,
    pair_iff _ (relabel_flight _ (relabel_flight hp H)) he.relabel.relabel]

theorem veto (hp : p.Valid) (H : p.Flight hp D f) (he : Nonnegative p hp)
    (h : possible p = false) : ¬Collisions D f := by
  rw [←test_iff hp H he]
  simp only [possible,Bool.or_eq_false_iff] at h
  simp [testAll,testPair,h.1.1,h.1.2,h.2]

end Tidal.LongRange

end ThreeBody.Space
