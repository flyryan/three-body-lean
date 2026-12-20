module

public import Bravo.Windows
public import Drive.Sharp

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
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
/-- All errors are absolute. The last bound is specific to the assigned
time interval and does not require a global inverse of the anomaly. -/
structure Fit (x ε s c d:ℝ):Prop where
  sign : ε=1 ∨ ε= -1
  vertical : |ε*s+0.998*sin d|≤0.042
  horizontal : |ε*c+0.998*cos d|≤0.042
  align : |d-s-x|≤0.905
  safe : |d-s|≤3.045

lemma inner (h:d∈Icc 0.05 (π-0.05)) : 0.043<sin d:=by
  have a:0.043<sin 0.05:=by
    have b:=abs_le.mp (Real.sin_bound (by norm_num : |(0.05:ℝ)|≤1))
    norm_num at b
    linarith only [b.1]
  rcases le_total d (π/2) with u|u
  · exact a.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) u h.1)
  rw [←sin_pi_sub d]
  exact a.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith only [u]) (by linarith only [h.2]))

variable {z:ℝ}

lemma Fit.center (g:Fit z ε 0 c d): |z|<0.955 ∧ ε*c< -0.954:=by
  have p:=abs_le.mp g.align
  have q:=abs_le.mp g.vertical
  have b:=abs_le.mp g.safe
  have h : |d|<0.05:=by
    by_contra! i
    have w:=inner (d:=|d|) ⟨i,abs_le.mpr (by constructor <;> linarith only [pi_gt_d20,b.1,b.2])⟩
    rcases le_total 0 d with a|a
    · rw [abs_of_nonneg a] at w
      linarith only [q.2,w]
    rw [abs_of_nonpos a,sin_neg] at w
    linarith only [q.1,w]
  have u:=pow_le_pow_left₀ (abs_nonneg _) h.le 2
  rw [sq_abs] at u
  refine ⟨abs_lt.mpr (by constructor <;> linarith only [p.1,p.2,(abs_lt.mp h).1,(abs_lt.mp h).2]),?_⟩
  linarith only [u,(abs_le.mp g.horizontal).2,one_sub_sq_div_two_le_cos (x:=d)]

lemma Fit.endBound (g:Fit z ε s c d) (hz:1.57≤z): ε*s<0:=by
  have p:=abs_le.mp g.align
  have v:=abs_le.mp g.vertical
  have h:=abs_le.mp g.safe
  have k: |s|≤|sin d|+0.042:=by
    have r:=abs_le.mp (le_refl |sin d|)
    have r₁:=abs_nonneg (sin d)
    rcases g.sign with rfl|rfl <;> rw [abs_le] <;>
      constructor <;> linarith only [v.1,v.2,r.1,r.2,r₁]
  have a:0≤d:=by
    by_contra! hy
    have w:=abs_sin_le_abs (x:=d)
    rw [abs_of_neg hy] at w
    linarith only [w,p.1,hz,k,neg_le_abs s]
  have b:d≤π:=by
    by_contra! hy
    have w:=abs_sin_le_abs (x:=d-π)
    rw [sin_sub_pi,abs_neg,abs_of_pos (sub_pos.mpr hy)] at w
    linarith only [w,k,le_abs_self s,pi_gt_d20,h.2]
  by_contra! hy
  have r:=sin_nonneg_of_nonneg_of_le_pi a b
  have m: |s|≤0.042:=by
    rcases g.sign with rfl|rfl <;> rw [abs_le] <;>
      constructor <;> linarith only [v.2,r,hy]
  have y:=inner (d:=d) ⟨by linarith only [p.1,hz,(abs_le.mp m).1],
    by linarith only [h.2,(abs_le.mp m).2,pi_gt_d20]⟩
  linarith only [y,v.2,hy]

lemma Fit.startBound (g:Fit z ε s c d) (hz:z≤ -1.57): 0<ε*s:=by
  have b:Fit (-z) ε (-s) c (-d):=by
    refine ⟨g.sign,?_,?_,?_,?_⟩
    · rw [sin_neg,mul_neg,mul_neg,←neg_add,abs_neg]
      exact g.vertical
    · simpa only [cos_neg] using g.horizontal
    · rw [show -d- -s- -z= -(d-s-z) by ring,abs_neg]
      exact g.align
    rw [show -d- -s= -(d-s) by ring,abs_neg]
    exact g.safe
  have x:=b.endBound (by linarith only [hz])
  linarith only [x]

end Bravo
