module

public import ThreeBody.SpatialEndpointRational
public import ThreeBody.SpatialPositiveExamples

/-! # Two asymmetric tests at the speed and time boundaries -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.TimeExamples
set_option maxHeartbeats 4000000

/-- Three unequal masses in a 3-4-5 triangle. The change of velocity of
the first pair has zero net momentum and angular momentum. -/
def scalene (g a b : ℚ) : Problem :=
  ⟨1,2,7/9,g,(![0,0,0],![3,0,0],![0,4,0]),
    (![2*b,0,0],![-3*a-b,0,0],![0,-4*a,0])⟩

def edge := scalene (4725/208) 2 1
def sameDate := scalene (28080/3587) 1 0

lemma edge_valid : edge.Valid := by decide +kernel
lemma date_valid : sameDate.Valid := by decide +kernel

theorem scalene_spin (g a b : ℚ) (h : (scalene g a b).Valid) :
    (scalene g a b).spin h = false := by
  rw [Problem.spin,Exact.Parameters.hasSpin,decide_eq_false_iff_not]
  rintro ⟨i,j,hij⟩
  apply hij
  fin_cases i <;> fin_cases j <;>
    norm_num [scalene,Problem.parameters,Exact.Parameters.ac,Exact.Parameters.bc,
      Exact.Parameters.spin,Exact.l,Exact.r,Exact.f] <;> ring

lemma boundary_level :
    let p := edge.parameters edge_valid
    p.energy edge.X edge.V = .gt ∧
    p.relative edge.X edge.V = -726/17 ∧
    p.speedLevel edge.X edge.V ((p.relative edge.X edge.V)^2) = .eq := by
  dsimp only
  decide +kernel

theorem boundary :
    let p := edge.parameters edge_valid
    p.lacksSpeed edge.X edge.V 0 = false ∧ p.marginal edge.X edge.V = true := by
  dsimp only
  decide +kernel

theorem edge_complete {D : Set ℝ} {f : ℝ → Triple3} (H : edge.Flight edge_valid D f) :
    Ici 0 ⊆ D := by
  apply edge.staticFuture_ok edge_valid H
  rw [Problem.staticFuture,boundary.2]
  exact Bool.or_true _

theorem free_data :
    let p := sameDate.parameters date_valid
    p.energy sameDate.X sameDate.V = .eq ∧ p.radial sameDate.X sameDate.V = true ∧
    p.central sameDate.X = false ∧ sameDate.parabolicDate date_valid = 2/3 := by
  dsimp only
  decide +kernel

end Enclosures.TimeExamples

end ThreeBody.Space
