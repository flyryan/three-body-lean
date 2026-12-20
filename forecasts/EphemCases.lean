module

public import Ephem.Exclusion
import BurrauKernel
import RightTriangle
import RightProof.Complete

/-! Exact rest data and the independently perturbed spatial families. -/
@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}

open Seven (masses)
open Newton.Family (Box9)
open Newton.Pythagoras

theorem first_box_excluded (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0) :
    ∃! f,Witness masses (1/2500) Q V f ∧ Obstruction masses f 72 (1751/1800) (7/60):=
  burrau Newton.Radix.checked hp hv

theorem first_rest_excluded :
    ∃! f,Witness masses (1/2500) Seven.initial 0 f ∧ Obstruction masses f 72 (1751/1800) (7/60):=
  first_box_excluded (Box9.refl (by positivity) _) (Box9.refl (by positivity) _)

theorem second_box_excluded (hp:Perturbed Q V) :
    ∃! f,Witness system (1/1000) Q V f ∧
      Obstruction system f 67 (104129/104976) (517/6480):=
  other Newton.Pythagoras.checked hp

theorem second_rest_excluded :
    ∃! f,Witness system (1/1000) Newton.Pythagoras.initial 0 f ∧
      Obstruction system f 67 (104129/104976) (517/6480):=
  second_box_excluded Perturbed.base

end Ephem
