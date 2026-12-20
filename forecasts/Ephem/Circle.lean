module

public import Ephem.Mean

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

def radius (p q x:ℝ) := 1-cosine p q x
def Disk (p q:ℝ) : Prop := p^2+q^2<1

lemma disk (a:B.Arc f T t) : Disk (firstLift M f t) (secondLift M f t) :=by
  have w:=a.rotation
  have j:0<‖moment (innerPos f t) (innerVel f t)‖:=
    (lt_of_lt_of_le B.angular (le_add_of_nonneg_right
      (B.cost_nonneg B.torque_pos.le (f t)))).trans_le w
  have e:=(state a).eccentricity
  exact lt_of_lt_of_eq (lt_add_of_pos_right _
    (sq_pos_of_pos (div_pos (mul_pos (state a).positive j) (gm_pos M)))) e

lemma sine_rate (p q x:ℝ) : HasDerivAt (sine p q) (cosine p q x) x :=
  turn_rate p q x

lemma cosine_rate (p q x:ℝ) : HasDerivAt (cosine p q) (-sine p q x) x :=
  side_rate p q x

lemma radius_rate (p q x:ℝ) : HasDerivAt (radius p q) (sine p q x) x:=by
  simpa only [neg_neg] using! (cosine_rate p q x).const_sub 1

lemma mean_rate (p q x:ℝ) : HasDerivAt (mean p q) (radius p q x) x:=
  ((hasDerivAt_id' x).sub (sine_rate p q x)).add_const p

lemma Disk.rotate (e:Disk p q) (x:ℝ): Disk (sine p q x) (cosine p q x):=by
  unfold Disk
  exact lt_of_eq_of_lt (height_preserved p q x) e

lemma Disk.pos (e:Disk p q) (x:ℝ): 0<radius p q x:=by
  unfold radius
  have k:=e.rotate x
  unfold Disk at k
  nlinarith only [k,sq_nonneg (sine p q x)]

lemma Disk.chord (e:Disk p q) (x:ℝ) : sine p q x^2 ≤ 2*radius p q x:=by
  have k:=e.rotate x
  unfold Disk at k
  unfold radius
  linarith only [k,sq_nonneg (1-cosine p q x)]

lemma Disk.monotone (e:Disk p q) : Monotone (mean p q):=by
  intro a b h
  exact increase h (fun t _=>⟨_,mean_rate p q t,(e.pos t).le⟩)

lemma sine_add (p q u v:ℝ):
    sine p q (u+v)=cos v*sine p q u+sin v*cosine p q u :=by
  unfold sine cosine
  rw [Real.sin_add,Real.cos_add];ring

lemma cosine_add (p q u v:ℝ):
    cosine p q (u+v)=cos v*cosine p q u-sin v*sine p q u:=by
  unfold cosine sine
  rw [Real.sin_add,Real.cos_add];ring

end Ephem
