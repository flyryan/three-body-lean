module

public import Ephem.Dates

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

/-! An interval test for an extremum that does not count turns recursively. -/

/-- Time in units of a nominal mean phase, measured from an extremum. -/
def delay (u t:ℝ) := 7.305105*(t-72)-(u+0.8060134)

structure Tag (p q u ε:ℝ) : Prop where
  sign : ε=1 ∨ ε= -1
  sine : |Ephem.sine p q u|≤0.00005
  cosine : |Ephem.cosine p q u+0.9887*ε|≤0.00003

lemma Tag.top (w:Inputs p q) (i:ℕ):Tag p q (pivot i) 1:=by
  have e:=w.peak i
  exact ⟨.inl rfl,e.sine,abs_le.mpr (by constructor <;> linarith only [e.cosine.1,e.cosine.2])⟩

lemma Tag.bottom (w:Inputs p q) (i:ℕ):Tag p q (pivot (i+1)-π) (-1):=by
  have e:=opposite (w.peak (i+1))
  exact ⟨.inr rfl,e.1,abs_le.mpr (by constructor <;> linarith only [e.2.1,e.2.2])⟩

private lemma small_control (z y:ℝ) (h:|z|≤1) (h':|y|≤a): |z*y|≤a:=by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans h'

lemma Tag.component (g:Tag p q u ε) (d:ℝ):
    |Ephem.sine p q (u+d) + ε*(0.9887*sin d)|≤0.00008 ∧
    |Ephem.cosine p q (u+d) + ε*(0.9887*cos d)|≤0.00008:=by
  have a₁:=abs_le.mp (small_control _ _ (abs_sin_le_one d) g.sine)
  have a₂:=abs_le.mp (small_control _ _ (abs_cos_le_one d) g.sine)
  have b₁:=abs_le.mp (small_control _ _ (abs_sin_le_one d) g.cosine)
  have b₂:=abs_le.mp (small_control _ _ (abs_cos_le_one d) g.cosine)
  rw [sine_add,cosine_add,abs_le,abs_le]
  constructor
  · constructor <;> linarith only [a₂.1,a₂.2,b₁.1,b₁.2]
  constructor <;> linarith only [a₁.1,a₁.2,b₂.1,b₂.2]

/-- Compare a single observation with a chosen half-turn. -/
structure At (x ε s c d:ℝ) : Prop where
  sign : ε=1 ∨ ε= -1
  phase : |d-s-x|≤0.167
  vertical : |ε*s+0.9887*sin d|≤0.0018
  horizontal : |ε*c+0.9887*cos d|≤0.0018

lemma meet (w:Inputs p q) (g:Tag p q u ε)
    (m:|mean p q θ-7.305105*(t-72)|≤0.165)
    (hs:|s-sine p q θ|≤0.0017)
    (hc:|c-cosine p q θ|≤0.0017):
    At (delay u t) ε s c (θ-u):=by
  have z:=g.component (θ-u)
  rw [show u+(θ-u)=θ by ring] at z
  have a:=abs_le.mp hs
  have b:=abs_le.mp hc
  have q₁:=abs_le.mp z.1
  have q₂:=abs_le.mp z.2
  have h:=abs_le.mp m
  rw [mean] at h
  refine ⟨g.sign,abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · unfold delay
    constructor <;> linarith only [a.1,a.2,h.1,h.2,w.initialS.1,w.initialS.2]
  · rcases g.sign with rfl|rfl <;> constructor <;> linarith only [q₁.1,q₁.2,a.1,a.2]
  rcases g.sign with rfl|rfl <;> constructor <;> linarith only [q₂.1,q₂.2,b.1,b.2]

end Drive
