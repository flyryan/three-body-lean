module

public import ThreeBody.SpatialPositiveAnswer

/-! # A longer forecast, an open endpoint and survival for all future times -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.TimeExamples
set_option maxHeartbeats 1500000

def line (g u v w : ℚ) : Problem :=
  ⟨1,1,1,g,(![-1,0,0],![0,0,0],![1,0,0]),(![u,0,0],![v,0,0],![w,0,0])⟩

def inward := line 1 2 0 (-2)
def tilted := line 1 (5/2) (-1) (-3/2)
def parabolic := line (2/5) 1 0 (-1)

lemma inward_valid : inward.Valid := by decide +kernel
lemma tilted_valid : tilted.Valid := by decide +kernel
lemma parabolic_valid : parabolic.Valid := by decide +kernel

theorem no_spin (g u v w : ℚ) (h : (line g u v w).Valid) :
    (line g u v w).spin h = false := by
  rw [Problem.spin,Exact.Parameters.hasSpin]
  rw [decide_eq_false_iff_not]
  rintro ⟨i,j,hij⟩
  apply hij
  fin_cases i <;> fin_cases j <;>
    norm_num [line,Exact.Parameters.spin,Exact.l,Exact.r,Exact.f]
  right
  ring

theorem old_declines : inward.guaranteed inward_valid (9/25) = false := by
  rw [Problem.guaranteed,show inward.spin inward_valid = false from
    no_spin _ _ _ _ inward_valid]
  decide +kernel

theorem two_terms : (inward.parameters inward_valid).lowerTime inward.X inward.V 2 =
    7/20 := by decide +kernel

theorem three_terms : (inward.parameters inward_valid).early inward.X inward.V (9/25) 3 =
    true := by decide +kernel

theorem three_accept : inward.advanced inward_valid (9/25) 3 = true := by
  simp [Problem.advanced,three_terms]

theorem reachable {D : Set ℝ} {f : ℝ → Triple3} (H : inward.Flight inward_valid D f) :
    (9/25:ℝ) ∈ D := by
  simpa using inward.advanced_time inward_valid H three_accept

theorem zero_lower : (parabolic.parameters parabolic_valid).lowerTime
    parabolic.X parabolic.V 1 = 2/3 := by decide +kernel

theorem strict_endpoint :
    (parabolic.parameters parabolic_valid).early parabolic.X parabolic.V (2/3) 1 = false :=
  by decide +kernel

theorem clipped : (tilted.parameters tilted_valid).lacksSpeed tilted.X tilted.V 0 = true :=
  by decide +kernel

theorem entire {D : Set ℝ} {f : ℝ → Triple3} (H : tilted.Flight tilted_valid D f) :
    Ici 0 ⊆ D := by
  rw [Problem.Flight,tilted.parameters_ok tilted_valid] at H
  exact Exact.Parameters.lacksSpeed_all (tilted.distinct tilted_valid) clipped H

end Enclosures.TimeExamples

end ThreeBody.Space
