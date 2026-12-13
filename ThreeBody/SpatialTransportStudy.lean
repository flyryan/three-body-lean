module

public import ThreeBody.SpatialFamilyCases
public import ThreeBody.SpaceNewtonTransportPhysical

/-! # Streaming tests with signed response matrices -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

/-- The family, the terminal position limit and the two integer scales
used for the signed response matrices. The request tolerance is also
the velocity limit. All numbers are independent of the proposed file. -/
structure Study where
  job : Request
  position : ℚ
  weight : ℕ
  scale : ℕ

def Study.valid (s : Study) :=
  0 < s.job.radius ∧ s.job.radius ≤ 1/65536 ∧ s.position ≤ s.job.tolerance

instance (s : Study) : Decidable s.valid := by unfold Study.valid; infer_instance

def Study.beginState (s : Study) :=
  Transport.beginState s.scale (7*s.job.radius) (seed s.job.radius)
    s.job.marks s.job.cuts s.job.brackets

def Study.next (s : Study) :=
  Transport.step s.weight s.scale gravityLaw (7*s.job.radius) s.job.floor

def Study.finish (s : Study) (z : Transport.State) :=
  if s.valid ∧ 0 < s.weight ∧ 0 < s.scale then
    Tight.finish (seed s.job.radius) s.job.stop s.job.floor s.position s.job.tolerance
      s.job.marks s.job.cuts s.job.brackets z.track
  else none

def Study.test (s : Study) (bs : List Transport.Bundle) :=
  if s.valid then
    Transport.accept s.weight s.scale gravityLaw (7*s.job.radius) (seed s.job.radius)
      s.job.stop s.job.floor s.position s.job.tolerance s.job.marks s.job.cuts
        s.job.brackets bs
  else none

/-- The executable checker keeps only the current state in memory. -/
theorem Study.streaming (s : Study) (bs : List Transport.Bundle) :
    (bs.foldlM s.next s.beginState).bind s.finish = s.test bs := by
  change (bs.foldlM s.next s.beginState).bind (fun z => s.finish z) = _
  unfold Study.finish Study.test Transport.accept
  by_cases h : s.valid
  · simp only [h,true_and,ite_true]
    by_cases hh : 0 < s.weight ∧ 0 < s.scale
    · simp only [hh]
      rfl
    simp only [hh,ite_false]
    cases bs.foldlM s.next s.beginState <;> rfl
  simp only [h,false_and,ite_false]
  cases bs.foldlM s.next s.beginState <;> rfl

end Newton.Family

end ThreeBody.Space
