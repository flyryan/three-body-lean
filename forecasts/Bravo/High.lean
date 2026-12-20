module

public import Bravo.Arc

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
def Observation (p q t r:ℝ) :=
  Readout 162 p q (0.7921*(t-67)) (0.0066*(t-67)+0.064) 0.041 25.30 25.58 r

lemma at_date (g:Snapshot (f 67) (deriv f 67)) (ht:(67:ℝ)∈D)
    (H:MaximalFlight system Q V D f) :
    ∃ p q:ℝ,Signal p q ∧ ∀ t:ℝ,67≤t → t∈D ∧
      rangeAt f t∈Ioo (1/324) 12.96 ∧ Observation p q t (rangeAt f t):=by
  refine ⟨firstLift system f 67,secondLift system f 67,⟨g.inputs.1,g.inputs.2⟩,?_⟩
  intro t hs
  have a:=g.settings.observe H ht hs (σ:=0.0066*(t-67)+0.064) (by linarith only [g.paid.1]) g.paid.2
  rw [gravity] at a
  refine ⟨a.1,?_,a.2⟩
  have y:=(Ephem.extend H ht g.check hs).inside
  refine ⟨?_,y.2⟩
  exact lt_of_eq_of_lt (by norm_num [Bounds.minimum,Flyout.floorRadius,outbound,system]) y.1

lemma high98 (s:Signal p q) (g:Observation p q 98.15 r) :
    12.32<r:=by
  have a:=s.peak 4
  have h: |0.7921*(98.15-67)-(mark 4+p)| ≤ 0.0015:=by
    rw [mark,abs_le]
    push_cast
    constructor <;> linarith only [s.initialS.1,s.initialS.2,pi_gt_d20,pi_lt_d20]
  have k:=abs_le.mp (Real.sin_bound (by norm_num : |(0.14:ℝ)|≤1))
  norm_num at k
  have j:=Readout.near g a.1 a.2 (d:=0.14) (by linarith only [k.1])
    (by linarith only [k.1,h])
  linarith only [j.1]

lemma high100 (s:Signal p q) (g:Observation p q 100 r) :
    9.4<r:=by
  have a:=s.peak 4
  have h: |0.7921*(100-67)-(mark 4+p)| ≤ 1.467:=by
    rw [mark,abs_le]
    push_cast
    constructor <;> linarith only [s.initialS.1,s.initialS.2,pi_gt_d20,pi_lt_d20]
  have k:=abs_le.mp (Real.sin_bound (by norm_num : |(0.97:ℝ)|≤1))
  norm_num at k
  have j:=Readout.near g a.1 a.2 (d:=0.97) (by linarith only [k.1])
    (by linarith only [k.1,h])
  linarith only [j.1]

lemma high193 (s:Signal p q) (g:Observation p q 193.34 r) :
    11.69<r:=by
  have a:=s.peak 16
  have h: |0.7921*(193.34-67)-(mark 16+p)| ≤ 0.0033:=by
    rw [mark,abs_le]
    push_cast
    constructor <;> linarith only [s.initialS.1,s.initialS.2,pi_gt_d20,pi_lt_d20]
  have k:=abs_le.mp (Real.sin_bound (by norm_num : |(0.47:ℝ)|≤1))
  norm_num at k
  have j:=Readout.near g a.1 a.2 (d:=0.47) (by linarith only [k.1])
    (by linarith only [k.1,h])
  linarith only [j.1]

end Bravo
