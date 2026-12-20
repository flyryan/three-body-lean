module

public import Ephem.Local
public import Ephem.Bridge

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
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

open Seven (masses)
open Search (realize point)

lemma peak_phase (h:Inputs p q) : |7.305105*(1000.2983-72)-(pivot 1079+p)|≤0.00051:=by
  rw [pivot,abs_le]
  push_cast
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20,h.initialS.1,h.initialS.2]

lemma low_phase (h:Inputs p q) : |7.305105*(999.8682-72)-(pivot 1079-π+p)|≤0.00017:=by
  rw [pivot,abs_le]
  push_cast
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20,h.initialS.1,h.initialS.2]

lemma high_radius (h:Inputs p q) (g:DataAt p q 1000.2983 r):
    r∈Ioo 1.095 1.102:=by
  have a:=h.peak 1079
  have k:=abs_le.mp (Real.sin_bound (by norm_num: |(0.085:ℝ)|≤1))
  norm_num at k
  have j:=Readout.near g a.sine a.cosine (d:=0.085) (by linarith only [k.1])
    (by linarith only [k.1,peak_phase h])
  constructor <;> linarith only [j.1,j.2]

lemma opposite (h:Lobe p q u) :
    |sine p q (u-π)|≤0.00005 ∧ cosine p q (u-π)∈Icc 0.98867 0.98873 :=by
  have hs:sine p q (u-π)= -sine p q u:=by
    rw [sine,sine,Real.cos_sub_pi,Real.sin_sub_pi];ring
  have hc:cosine p q (u-π)= -cosine p q u:=by
    rw [cosine,cosine,Real.cos_sub_pi,Real.sin_sub_pi];ring
  rw [hs,hc,abs_neg]
  exact ⟨h.sine,by constructor <;> linarith only [h.cosine.1,h.cosine.2]⟩

lemma low_radius (h:Inputs p q) (g:DataAt p q 999.8682 r):
    r < 0.284:=by
  have a:=opposite (h.peak 1079)
  have k:=abs_le.mp (Real.sin_bound (by norm_num: |(1:ℝ)|≤1))
  norm_num at k
  have j:=Readout.near g a.1 a.2 (d:=1) (by linarith only [k.1])
    (by linarith only [k.2,low_phase h])
  linarith only [j.2]

end Ephem
