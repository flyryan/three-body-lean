module

public import ThreeBody.SpaceFlyoutPartition
public import ThreeBody.SpaceFlyoutHitReports

/-! # A collinear family spanning negative, zero and positive energy -/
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
open Ejection.Line (pt Inline)

def system : Masses := ⟨1,1,1,2303/7485,one_pos,one_pos,one_pos,by norm_num⟩

def points : Triple3 := (pt 24,pt (-(1/2)),pt (1/2))
def speeds (k : ℝ) : Triple3 := (pt k,pt 0,pt 0)

lemma ordinary : Sundman.ordinary points := by
  rw [ordinary_edges]
  norm_num [points,←norm_pos_iff]

lemma aligned (k : ℝ) : Inline points ∧ Inline (speeds k) := by
  simp [Inline,Ejection.Frame.send,points,speeds]

lemma energy (k : ℝ) : system.energyOf points (speeds k) = (k^2-1)/3 := by
  norm_num [Masses.energyOf,Masses.spread,Masses.binding,Masses.relative,
    Masses.total,system,points,speeds,real_inner_self_eq_norm_sq,sq_abs]
  ring

lemma offset_pos : Flyout.offset system points = pt 24 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,points,pt]

lemma offset_vel (k : ℝ) : Flyout.offset system (speeds k) = pt k := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,speeds,pt]

lemma read (A : MaximalFlight system points (speeds k) D f) :
    innerRadius (f 0) = 1 ∧ rho system f 0 = 24 ∧ radialSpeed system f 0 = k := by
  have hu : deriv (jacobi system f) 0 = Flyout.offset system (speeds k) :=
    (Flyout.offset_deriv system A.velocity).deriv
  rw [Ejection.radialSpeed,hu,Ejection.jacobi,Detection.rho,A.position,
    offset_vel,offset_pos,Early.outward,Ejection.Line.pt_norm]
  refine ⟨?_,?_,?_⟩
  · norm_num [innerRadius,pair,points]
  · norm_num
  norm_num [dot3,pt]

/-- The trial radius is kept within half a percent of the initial side. -/
lemma opened (A : MaximalFlight system points (speeds k) D f) (hk : 2/3 ≤ k) :
    Opening system (system.energyOf points (speeds k)) (201/200) f 0 := by
  obtain ⟨ha,hb,hc⟩ := read A
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hk 2
  have hd : clearance system (201/200) f 0 = 4599/200 := by rw [clearance,hb]; norm_num
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩ <;>
    simp only [ha,hc,hd,Ejection.reserve,energy] <;>
    norm_num [binding,outerMass,
      Detection.gravity,system,Masses.total] <;> linarith only [hk,hh]

end ThreeSpeeds

end BoundedPair
end Tidal

end ThreeBody.Space
