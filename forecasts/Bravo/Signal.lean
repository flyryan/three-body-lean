module

public import Bravo.Index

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
structure Tag (p q u ε:ℝ) : Prop where
  sign : ε=1 ∨ ε= -1
  sine : |Ephem.sine p q u|≤0.00021
  cosine : |Ephem.cosine p q u+0.998*ε|≤0.0004

lemma tags (w:Signal p q) (i:ℕ) : Tag p q (goal i) (sign i):=by
  rcases Nat.even_or_odd i with ⟨k,e⟩|⟨k,e⟩
  · rw [e,←two_mul,goal_even,sign_even]
    have h:=w.trough k
    exact ⟨.inr rfl,h.1,abs_le.mpr (by constructor <;> linarith only [h.2.1,h.2.2])⟩
  rw [e,goal_odd,sign_odd]
  have h:=w.peak (k+1)
  exact ⟨.inl rfl,h.1,abs_le.mpr (by constructor <;> linarith only [h.2.1,h.2.2])⟩

private lemma small_control (z y:ℝ) (h:|z|≤1) (h':|y|≤a): |z*y|≤a:=by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans h'

lemma Tag.component (g:Tag p q u ε) (d:ℝ):
    |Ephem.sine p q (u+d) + ε*(0.998*sin d)|≤0.00061 ∧
    |Ephem.cosine p q (u+d) + ε*(0.998*cos d)|≤0.00061:=by
  have a₁:=abs_le.mp (small_control _ _ (abs_sin_le_one d) g.sine)
  have a₂:=abs_le.mp (small_control _ _ (abs_cos_le_one d) g.sine)
  have b₁:=abs_le.mp (small_control _ _ (abs_sin_le_one d) g.cosine)
  have b₂:=abs_le.mp (small_control _ _ (abs_cos_le_one d) g.cosine)
  rw [sine_add,cosine_add,abs_le,abs_le]
  constructor
  · constructor <;> linarith only [a₂.1,a₂.2,b₁.1,b₁.2]
  constructor <;> linarith only [a₁.1,a₁.2,b₂.1,b₂.2]


lemma fit (g:Signal p q) (hi:i<33) (ht:t∈Icc (boundary i) (boundary (i+1)))
    (m:|θ-s+p-0.7921*(t-67)|≤0.0066*(t-67)+0.023)
    (hs:|s-sine p q θ|≤0.041)
    (hc:|c-cosine p q θ|≤0.041):
    Fit (offset i t) (sign i) s c (θ-goal i):=by
  have v:=tags g i
  have z:=v.component (θ-goal i)
  rw [show goal i+(θ-goal i)=θ by ring] at z
  have a:=abs_le.mp hs
  have b:=abs_le.mp hc
  have q₁:=abs_le.mp z.1
  have q₂:=abs_le.mp z.2
  have h:=abs_le.mp m
  have j: |θ-goal i-s-offset i t|≤cost t:=by
    rw [abs_le,offset,cost]
    constructor <;> linarith only [g.initialS.1,g.initialS.2,h.1,h.2]
  refine ⟨v.sign,abs_le.mpr ?_,abs_le.mpr ?_,j.trans ?_,abs_le.mpr ?_⟩
  · rcases v.sign with h|h <;> rw [h] at q₁ ⊢ <;> constructor <;>
      linarith only [a.1,a.2,q₁.1,q₁.2]
  · rcases v.sign with h|h <;> rw [h] at q₂ ⊢ <;> constructor <;>
      linarith only [b.1,b.2,q₂.1,q₂.2]
  · unfold cost
    linarith only [(duration hi ht).2]
  constructor <;> linarith only [(abs_le.mp j).1,(abs_le.mp j).2,(safe hi ht).1,(safe hi ht).2]

end Bravo
