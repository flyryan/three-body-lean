module

public import Ephem.Readout
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

def pivot (N:ℕ):ℝ:=π/3-0.0941+(N:ℝ)*(2*π)

lemma pivot_trig (N:ℕ):
    sin (pivot N)∈Icc 0.81520 0.81522 ∧ cos (pivot N)∈Icc 0.57915 0.57917:=by
  rw [pivot,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,Real.sin_sub,Real.cos_sub,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  have a:=abs_le.mp (Real.sin_bound (by norm_num : |(0.0941:ℝ)|≤1))
  have b:=abs_le.mp (Real.cos_bound (by norm_num : |(0.0941:ℝ)|≤1))
  norm_num at a b
  have lo : (1.7320508:ℝ)≤√3:=by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hi : √3≤1.7320509:=by
    apply (Real.sqrt_le_iff.mpr);norm_num
  have c₁:=mul_le_mul lo (show 0.995572≤cos 0.0941 by linarith only [Real.one_sub_sq_div_two_le_cos (x:=(0.0941:ℝ))])
    (by norm_num) (sqrt_nonneg _)
  have c₂:=mul_le_mul hi (show cos 0.0941≤0.995577 by linarith only [b.1,b.2])
    (by linarith only [b.1,b.2]) (by norm_num)
  have s₁:=mul_le_mul lo (show 0.093961≤sin 0.0941 by linarith only [a.1,a.2])
    (by norm_num) (sqrt_nonneg _)
  have s₂:=mul_le_mul hi (show sin 0.0941≤0.093962 by linarith only [a.1,a.2])
    (by linarith only [a.1,a.2]) (by norm_num)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [c₁,c₂,s₁,s₂,a.1,a.2,b.1,b.2]

structure Inputs (p q:ℝ):Prop where
  initialS : p∈Icc 0.8060133 0.8060135
  initialC : q∈Icc (-0.5726031) (-0.5726028)

structure Lobe (p q u:ℝ):Prop where
  sine : |Ephem.sine p q u|≤0.00005
  cosine : Ephem.cosine p q u∈Icc (-0.98873) (-0.98867)

theorem Inputs.peak (hp:Inputs p q) (N:ℕ):Lobe p q (pivot N):=by
  obtain ⟨s,c⟩:=pivot_trig N
  have w: -q∈Icc 0.5726028 0.5726031:=by
    constructor <;> linarith only [hp.initialC.1,hp.initialC.2]
  have i:=hp.initialS
  have sc:0≤sin (pivot N):=le_trans (by norm_num) s.1
  have cc:0≤cos (pivot N):=le_trans (by norm_num) c.1
  have pi:0≤p:=le_trans (by norm_num) i.1
  have nq:0≤ -q:=le_trans (by norm_num) w.1
  constructor
  · rw [sine,abs_le]
    constructor
    · linarith only [mul_le_mul c.1 i.1 (by norm_num) cc,mul_le_mul s.2 w.2 nq (by norm_num)]
    · linarith only [mul_le_mul c.2 i.2 pi (by norm_num),mul_le_mul s.1 w.1 (by norm_num) sc]
  rw [cosine]
  constructor
  · linarith only [mul_le_mul s.2 i.2 pi (by norm_num),mul_le_mul c.2 w.2 nq (by norm_num)]
  · linarith only [mul_le_mul s.1 i.1 (by norm_num) sc,mul_le_mul c.1 w.1 (by norm_num) cc]

end Ephem
