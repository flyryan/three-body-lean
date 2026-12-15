module

public import ThreeBody.SpaceFlyoutRepeated

/-! # An exact negative-energy collinear release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

namespace Recurrent
open Line (pt Inline)

/-- Unit masses and gravity. The pair starts at rest, one unit
apart. The third body starts twenty-four units from its midpoint
and is moving away at unit speed. -/
def system : Masses := ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩

def startPos : Triple3 := (pt 24,pt (-(1/2)),pt (1/2))
def startVel : Triple3 := (pt 1,pt 0,pt 0)

lemma ordinary : Sundman.ordinary startPos := by
  rw [ordinary_edges]
  norm_num [startPos,←norm_pos_iff]

lemma aligned : Inline startPos ∧ Inline startVel := by
  simp [Inline,Frame.send,startPos,startVel]

lemma energy :
    system.energyOf startPos startVel = -(2/3+2/47+2/49) := by
  norm_num [Masses.energyOf,Masses.spread,Masses.binding,Masses.relative,
    Masses.total,system,startPos,startVel,real_inner_self_eq_norm_sq]

lemma short : Short system (system.energyOf startPos startVel) 4 := by
  constructor
  · norm_num
  rw [energy]
  norm_num [weight,system]

lemma offset_pos : Flyout.offset system startPos = pt 24 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,startPos,pt]

lemma offset_vel : Flyout.offset system startVel = pt 1 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,startVel,pt]

lemma radius : outerRadius system startPos = 24 := by
  rw [outerRadius,offset_pos]
  norm_num

lemma first_gap : gap system 4 startPos = 16 := by
  rw [gap,radius]
  norm_num [separation,startPos,min_def]

lemma first_speed : Flyout.speed system startPos startVel = 1 := by
  rw [Flyout.speed,offset_pos,offset_vel,Early.outward,Line.pt_norm]
  norm_num [dot3,pt]

lemma initial (A : MaximalFlight system startPos startVel D f) :
    Signal system 4 f 0 ∧ distance system 4 f 0 = 16 ∧ radialSpeed system f 0 = 1 := by
  have hg : distance system 4 f 0 = 16 := by rw [distance,A.position,first_gap]
  have hd : radialSpeed system f 0 = 1 := by
    have hu : deriv (jacobi system f) 0 = Flyout.offset system startVel :=
      (Flyout.offset_deriv system A.velocity).deriv
    rw [radialSpeed,hu,jacobi,A.position]
    exact first_speed
  have hn : Detection.gravity system = 3 := by norm_num [Detection.gravity,system,Masses.total]
  refine ⟨⟨?_,?_,?_⟩,hg,hd⟩ <;> norm_num [hg,hd,hn]

end Recurrent

end Ejection
end Tidal

end ThreeBody.Space
