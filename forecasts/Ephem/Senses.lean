module

public import Ephem.Profile
public import Ephem.Fine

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

def pos₀ := realize fine.q
def vel₀ := realize fine.v
def awayA := Flyout.offset masses
def sideAB (P:Triple3) := P.2.1-P.1
def sideAC (P:Triple3) := P.2.2-P.1

lemma shift {w z:E} (hx: ‖x-w‖≤a) (hy: ‖y-z‖≤a) : ‖(x-y)-(w-z)‖≤2*a:=by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith only [hx,hy])

lemma offsets (hz: ‖P-Q‖≤d) :
    ‖pair P-pair Q‖≤2*d ∧ ‖awayA P-awayA Q‖≤4*d ∧
    ‖sideAB P-sideAB Q‖≤2*d ∧ ‖sideAC P-sideAC Q‖≤2*d:=by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff,max_le_iff] at hz
  have p:=shift hz.2.2 hz.2.1
  refine ⟨p,?_,shift hz.2.1 hz.1,shift hz.2.2 hz.1⟩
  have y:=shift hz.1 hz.2.1
  have v:0≤d:=(norm_nonneg _).trans hz.1
  unfold awayA Flyout.offset
  rw [sub_sub_sub_comm,←smul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (right_pos masses).le,
    show right masses=5/9 by norm_num [right,masses]]
  unfold pair
  linarith only [p,y,v]

lemma sqrt_read (hx: ‖x-y‖ ≤ d) (hq:0≤b-d)
    (L:(a+d)^2≤‖y‖^2) (H:‖y‖^2≤(b-d)^2) : ‖x‖∈Icc a b:=by
  have k:=abs_le.mp ((abs_norm_sub_norm_le _ _).trans hx)
  constructor
  · linarith only [le_of_sq_le_sq L (norm_nonneg _),k.1]
  · linarith only [le_of_sq_le_sq H hq,k.2]

lemma dot_read {w z:E} (hx: ‖x-w‖≤d) (hy: ‖y-z‖≤d) (h:‖x‖+‖y‖+d≤c)
    (L:a+d*c≤⟪w,z⟫) (H:⟪w,z⟫≤b-d*c): ⟪x,y⟫∈Icc a b:=by
  have hd:0≤d:=(norm_nonneg _).trans hx
  have hz:‖z‖≤ ‖y‖+d:=by linarith only [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans hy)).1]
  have hu:=abs_le.mp ((abs_real_inner_le_norm (x-w) z).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have hv:=abs_le.mp ((abs_real_inner_le_norm x (y-z)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  rw [inner_sub_left] at hu
  rw [inner_sub_right] at hv
  have r:=mul_le_mul_of_nonneg_left (show ‖x‖+‖z‖≤c by linarith only [h,hz]) hd
  constructor <;> linarith only [r,hu.1,hu.2,hv.1,hv.2,L,H]

end Ephem
