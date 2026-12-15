module

public import ThreeBody.SpaceFlyoutMany

/-! # Three energy signs on actual rational inputs, computed by the kernel -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
namespace ThreeSpeeds
open Enclosures

def input (k : ℚ) : Problem :=
  ⟨1,1,1,2303/7485,(![24,0,0],![-1/2,0,0],![1/2,0,0]),
    (![k,0,0],![0,0,0],![0,0,0])⟩

theorem valid (k : ℚ) : (input k).Valid := by
  change (input 1).Valid
  decide +kernel

lemma masses_eq (k : ℚ) (h : (input k).Valid) : ((input k).system h).physical = system := by
  simp [System.physical,Problem.system,system,input]

lemma x_eq (k : ℚ) : Search.realize (input k).X = points := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [Search.realize,Search.point,points,Ejection.Line.pt,input]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [Search.realize,Search.point,points,Ejection.Line.pt,input]

lemma v_eq (k : ℚ) : Search.realize (input k).V = speeds k := by
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [Search.realize,Search.point,speeds,Ejection.Line.pt,input]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    norm_num [Search.realize,Search.point,speeds,Ejection.Line.pt,input]

lemma physical_iff (k : ℚ) (h : (input k).Valid) :
    (input k).Flight h D f ↔ MaximalFlight system points (speeds k) D f := by
  rw [Problem.Flight,masses_eq,x_eq,v_eq]

/-- The energy signs of the literal inputs are computed over the reals. -/
lemma three_values :
    system.energyOf points (speeds ((2/3:ℚ):ℝ)) = -5/27 ∧
    system.energyOf points (speeds ((1:ℚ):ℝ)) = 0 ∧
    system.energyOf points (speeds ((2:ℚ):ℝ)) = 1 := by
  norm_num [energy]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
/-- The kernel checks each actual Boolean. -/
theorem launches :
    Enclosures.Partition.launch (input (2/3)) 32 = true ∧
    Enclosures.Partition.launch (input 1) 32 = true ∧
    Enclosures.Partition.launch (input 2) 32 = true := by
  refine ⟨?_,?_,?_⟩
  all_goals
    rw [Enclosures.Partition.launch,dite_eq_left (valid _),Enclosures.Partition.initial]
    simp only [memo_eq,System.energy,System.spread,System.weighted,System.binding,
      System.potential,Number.quotient,Depart.recip_ready]
    decide +kernel

end ThreeSpeeds

end BoundedPair
end Tidal

end ThreeBody.Space
