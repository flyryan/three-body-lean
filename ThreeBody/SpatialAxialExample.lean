module

public import ThreeBody.SpatialAxialLine

/-! # A nonsymmetric launch with three different masses -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

namespace Axial.Trial

open Ejection.Line (pt Inline)
open Burrau
open Detection (innerRadius outerRadius rho)
open Ejection (radialSpeed)
open Endpoint

def system : Masses := ⟨3,4,5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def positions : Triple3 := (pt 5,pt 0,pt 1)
def velocities : Triple3 := (pt 4,pt 0,pt 0)

lemma ordinary : Sundman.ordinary positions := by
  rw [ordinary_edges]
  norm_num [positions,←norm_pos_iff]

lemma aligned : Inline positions ∧ Inline velocities := by
  simp [Inline,Ejection.Frame.send,positions,velocities]

lemma energy : system.energyOf positions velocities = -(163/20) := by
  norm_num [Masses.energyOf,Masses.spread,Masses.binding,Masses.relative,
    Masses.total,system,positions,velocities,real_inner_self_eq_norm_sq]

lemma offset_pos : Flyout.offset system positions=pt (40/9) := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,positions,pt]

lemma offset_vel : Flyout.offset system velocities=pt 4 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,velocities,pt]

lemma start (H : MaximalFlight system positions velocities D f) :
    rho system f 0=40/9 ∧ radialSpeed system f 0=4 ∧ innerRadius (f 0)=1 := by
  have hd : deriv (jacobi system f) 0=Flyout.offset system velocities :=
    (Flyout.offset_deriv system H.velocity).deriv
  rw [rho,radialSpeed,hd,jacobi,H.position]
  refine ⟨?_,?_,?_⟩
  · rw [offset_pos]
    norm_num
  · rw [offset_pos,offset_vel,Early.outward,Ejection.Line.pt_norm]
    norm_num [dot3,pt]
  norm_num [innerRadius,pair,positions]

lemma certified (H : MaximalFlight system positions velocities D f) :
    Border system (system.energyOf positions velocities) (6/5) f 0 := by
  obtain ⟨hr,hv,hp⟩ := start H
  constructor <;> simp only [score,hr,hv,hp,energy] <;>
    norm_num [spare,potential,work,light,heavy,left,right,pairProduct,outerMass,system,
      Detection.gravity,Masses.total]

lemma eligible : Allowed system := comparable (by norm_num [system]) (by norm_num [system])

theorem future (H : MaximalFlight system positions velocities D f)
    (hs : 0 < s) (hc : lengthAt f s=0) : EightAlone system positions velocities D f s :=
  line_eight H aligned.1 aligned.2 eligible (certified H) H.flight.origin hs hc

end Axial.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
