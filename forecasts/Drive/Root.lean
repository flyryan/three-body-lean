module

public import Drive.Tag
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

/-- A zero can occur only in a short central time interval. -/
lemma At.center (g:At x ε 0 c d) (h:|x|≤1.8):
    |x|≤0.173 ∧ ε*c∈Icc (-0.9906) (-0.9868):=by
  have z:=abs_le.mp g.phase
  have e:|d|≤2:=abs_le.mpr (by
    constructor <;> linarith only [z.1,z.2,(abs_le.mp h).1,(abs_le.mp h).2])
  have a: |sin d|≤0.0019:=by
    have q:=abs_le.mp g.vertical
    exact abs_le.mpr (by constructor <;> linarith only [q.1,q.2])
  have b:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) e 2) (abs_nonneg d)
  have t:=abs_sub_sin_le d
  have hd: |d|≤0.006:=by
    linarith only [a,b,t,show |d|≤|d-sin d|+|sin d| from
      (by simpa using abs_add_le (d-sin d) (sin d))]
  have he:=pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  have j:=abs_le.mp g.horizontal
  refine ⟨abs_le.mpr ?_,?_⟩
  · constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,z.1,z.2]
  constructor <;> linarith only [he,j.1,j.2,Real.one_sub_sq_div_two_le_cos (x:=d),cos_le_one d]

lemma At.small (g:At x ε s c d): |s|≤1:=by
  have a:=abs_le.mp (abs_sin_le_one d)
  have z:=abs_le.mp g.vertical
  rw [abs_le]
  rcases g.sign with rfl|rfl <;> constructor <;> linarith only [a.1,a.2,z.1,z.2]

lemma At.endBound (g:At x ε s c d) (h:x∈Icc (π/2) 1.8):ε*s<0:=by
  have i:|d-π/2|≤1.4:=by
    have a:=abs_le.mp g.phase
    have b:=abs_le.mp g.small
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,h.1,h.2,pi_gt_d20]
  have j:=pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs] at j
  have e:=one_sub_sq_div_two_le_cos (x:=d-π/2)
  rw [Real.cos_sub_pi_div_two] at e
  linarith only [j,e,(abs_le.mp g.vertical).2]

lemma At.startBound (g:At x ε s c d) (h:x∈Icc (-1.8) (-(π/2))):0<ε*s:=by
  have w:At (-x) ε (-s) c (-d):=by
    refine ⟨g.sign,?_,?_,?_⟩
    · rw [show -d - -s - -x= -(d-s-x) by ring,abs_neg]
      exact g.phase
    · rw [Real.sin_neg,show ε * -s+0.9887 * -sin d= -(ε*s+0.9887*sin d) by ring,abs_neg]
      exact g.vertical
    rw [Real.cos_neg]
    exact g.horizontal
  have t:=w.endBound ⟨by linarith only [h.2],by linarith only [h.1]⟩
  linarith only [t]

end Drive
