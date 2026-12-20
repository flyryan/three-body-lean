module

public import Bravo.Calibrate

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
def mark (i:ℕ):ℝ:= -0.231326+(i:ℝ)*(2*π)

structure Signal (p q:ℝ):Prop where
  initialS : p∈Icc (-0.22894) (-0.22874)
  initialC : q∈Icc (-0.97168) (-0.97144)

lemma Signal.peak (g:Signal p q) (i:ℕ):
    |sine p q (mark i)| ≤ 0.00021 ∧
    cosine p q (mark i)∈Icc (-0.9984) (-0.9977):=by
  have v := abs_le.mp (Real.sin_bound (by norm_num : |(0.231326:ℝ)|≤1))
  have w := abs_le.mp (Real.cos_bound (by norm_num : |(0.231326:ℝ)|≤1))
  norm_num at v w
  have s : sin 0.231326∈Icc 0.229256 0.229270:=by
    constructor <;> linarith only [v.1,v.2]
  have c : cos 0.231326∈Icc 0.973095 0.973394:=by
    constructor <;> linarith only [w.1,w.2]
  have a : -p∈Icc 0.22874 0.22894:=by
    constructor <;> linarith only [g.initialS.1,g.initialS.2]
  have b : -q∈Icc 0.97144 0.97168:=by
    constructor <;> linarith only [g.initialC.1,g.initialC.2]
  have pa:=le_trans (by norm_num: (0:ℝ)≤0.22874) a.1
  have pb:=le_trans (by norm_num: (0:ℝ)≤0.97144) b.1
  have cs:=le_trans (by norm_num: (0:ℝ)≤0.973095) c.1
  have ss:=le_trans (by norm_num: (0:ℝ)≤0.229256) s.1
  rw [sine,cosine,mark,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,sin_neg,cos_neg,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [mul_le_mul s.1 b.1 (by norm_num) ss, mul_le_mul c.2 a.2 pa (by norm_num)]
  · linarith only [mul_le_mul s.2 b.2 pb (by norm_num), mul_le_mul c.1 a.1 (by norm_num) cs]
  · linarith only [mul_le_mul s.2 a.2 pa (by norm_num), mul_le_mul c.2 b.2 pb (by norm_num)]
  · linarith only [mul_le_mul s.1 a.1 (by norm_num) ss, mul_le_mul c.1 b.1 (by norm_num) cs]

lemma Signal.trough (g:Signal p q) (i:ℕ):
    |sine p q (mark i+π)| ≤0.00021 ∧
    cosine p q (mark i+π)∈Icc 0.9977 0.9984:=by
  have hs:sine p q (mark i+π)= -sine p q (mark i):=by
    rw [sine,sine,Real.cos_add_pi,Real.sin_add_pi];ring
  have hc:cosine p q (mark i+π)= -cosine p q (mark i):=by
    rw [cosine,cosine,Real.cos_add_pi,Real.sin_add_pi];ring
  rw [hs,hc,abs_neg]
  exact ⟨(g.peak i).1,by constructor <;> linarith only [(g.peak i).2.1,(g.peak i).2.2]⟩

end Bravo
