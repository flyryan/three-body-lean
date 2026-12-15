module

public import ThreeBody.SpatialEscapeMinimum
public import ThreeBody.SpatialEscapeWindows

/-! # An exact launch on both boundaries -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


namespace LimitCase
open Ejection.Line (pt Inline)

/-- The initial data are rational. B and C initially move apart. -/
def system : Masses := ⟨1,1,1,245/968,by norm_num,by norm_num,by norm_num,by norm_num⟩
def positions : Triple3 := (pt (7/4),pt (-(1/2)),pt (1/2))
def velocities : Triple3 := (pt 1,pt (-(25/132)),pt (25/132))

lemma ordinary : Sundman.ordinary positions := by
  rw [ordinary_edges]
  norm_num [positions,←norm_pos_iff]

lemma aligned : Inline positions ∧ Inline velocities := by
  simp [Inline,Ejection.Frame.send,positions,velocities]

lemma energy : system.energyOf positions velocities = -(35/176) := by
  norm_num [Masses.energyOf,Masses.spread,Masses.binding,Masses.relative,
    Masses.total,system,positions,velocities,real_inner_self_eq_norm_sq]

lemma offset_pos : Flyout.offset system positions = pt (7/4) := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,positions,pt]

lemma offset_vel : Flyout.offset system velocities = pt 1 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,velocities,pt]

lemma radius : outerRadius system positions = 7/4 := by
  rw [outerRadius,offset_pos]
  norm_num

lemma speed : Flyout.speed system positions velocities = 1 := by
  rw [Flyout.speed,offset_pos,offset_vel,Early.outward,Ejection.Line.pt_norm]
  norm_num [dot3,pt]

lemma sizes :
    innerRadius positions = 1 ∧ heavy system = 1/2 ∧
    outerMass system = 2/3 ∧ pairProduct system = 245/968 := by
  norm_num [positions,innerRadius,pair,heavy,left,right,system,outerMass,Masses.total,pairProduct]

lemma payment : spare system (14/11) (7/4) 1 = 0 := by
  norm_num [spare,potential,work,light,heavy,left,right,system,Detection.gravity,Masses.total]

lemma cutoff : optimal system (system.energyOf positions velocities) (7/4) = 14/11 := by
  have hc := critical_spec system (by norm_num : (0:ℝ) < 7/4)
  have hk : marginal system (7/4) (14/11) < pairProduct system := by
    norm_num [marginal,scale,stretch,light,heavy,left,right,system,outerMass,
      Detection.gravity,Masses.total,pairProduct]
  have hh : 14/11 ≤ critical system (7/4) := by
    by_contra! ha
    have h := marginal_lt (R:=7/4) hc.1 ha (by rw [sizes.2.1];norm_num)
    exact (hc.2.2 ▸ h : pairProduct system < marginal system (7/4) (14/11)).not_ge hk.le
  rw [optimal,energy,sizes.2.2.2,ite_eq_left (by norm_num)]
  rw [show (245/968:ℝ) / - -(35/176) = 14/11 by norm_num]
  exact min_eq_right hh

end LimitCase

end Tidal.Endpoint

end ThreeBody.Space
