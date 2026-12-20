module

public import Drive.Clock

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

def signal (f:ℝ→Triple3) (ε:ℝ) (t:ℝ) := ε*S f t

lemma Span.zero (h:Span f) (g:Tag (S f 72) (C f 72) u ε)
    (ht:t∈Icc (72:ℝ) 1001) (b:|delay u t|≤1.8)
    (hz:signal f ε t=0):
    |delay u t|≤0.173 ∧ ε*C f t∈Icc (-0.9906) (-0.9868):=by
  have z:S f t=0:=by
    unfold signal at hz
    rcases g.sign with rfl|rfl <;> linarith only [hz]
  obtain ⟨_,k⟩:=h.compared g ht
  rw [z] at k
  exact k.center b

lemma Span.down (h:Span f) (g:Tag (S f 72) (C f 72) u ε)
    (ht:t∈Icc (72:ℝ) 1001) (b:|delay u t|≤1.8)
    (hz:signal f ε t=0):
    ∃ d<0,HasDerivAt (signal f ε) d t:=by
  have v: ε*C f t ≤ -0.9868:=(h.zero g ht b hz).2.2
  have m:=mul_le_mul_of_nonneg_left v
    (le_trans (show (0:ℝ)≤3 by norm_num) (h.angular ht))
  refine ⟨_,?_,(h.along ht).const_mul ε⟩
  have a:=abs_le.mp (h.small ht)
  have j: ε*perturb driftQ masses f t≤0.001:=by
    rcases g.sign with rfl|rfl <;> linarith only [a.1,a.2]
  linarith only [m,h.angular ht,j]

lemma extremal (h:Span f) (ht:t∈Icc (72:ℝ) 1001)
    (w:ε*C f t∈Icc (-0.9906) (-0.9868)):
    (ε=1 → rangeAt f t∈Ioo 1.0976 1.0999) ∧
    (ε= -1 → rangeAt f t∈Ioo 0.00519 0.00730):=by
  have u:=h.energy ht
  constructor <;> rintro rfl <;> constructor <;> linarith only [w.1,w.2,u.1,u.2]

/-- The signal differs from the signed separation velocity only by
a strictly positive multiplier. -/
lemma Span.read (h:Span f) (ht:t∈Icc (72:ℝ) 1001):
    ∃ a>0,HasDerivAt (rangeAt f) (a*S f t) t:=by
  have z:=h.trace.restrict ht
  have i:0<energyRoot masses f t:=(state z).positive
  have w:0<rangeAt f t:=(state z).pos
  refine ⟨gm masses/(rangeAt f t*energyRoot masses f t),div_pos (gm_pos _) (mul_pos w i),?_⟩
  have a:HasDerivAt (rangeAt f) (⟪innerPos f t,innerVel f t⟫/rangeAt f t) t:=
    radial_rate (state z).pos (motion z).1
  have S_eq:S f t = energyRoot masses f t*⟪innerPos f t,innerVel f t⟫/gm masses := rfl
  rw [S_eq]
  have k:=gm_pos masses
  convert a using 1
  field_simp

end Drive
