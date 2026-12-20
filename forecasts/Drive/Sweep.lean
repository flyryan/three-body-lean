module

public import Drive.Cross
public import Drive.Stable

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

/-- One strict turn, including the signs of the velocity on either side. -/
structure Turn (r:ℝ→ℝ) (ε a b t:ℝ) : Prop where
  inside : t∈Ioo a b
  zero : deriv r t = 0
  before : ∀ s∈Ico a t,0<ε*deriv r s
  after : ∀ s∈Ioc t b,ε*deriv r s<0
  rise : StrictMonoOn (fun s=>ε*r s) (Icc a t)
  fall : StrictAntiOn (fun s=>ε*r s) (Icc t b)

lemma Span.velocity (h:Span f) (ht:t∈Icc (72:ℝ) 1001) (ε:ℝ) :
    ∃ a>0,HasDerivAt (fun t=> ε*rangeAt f t) (a*signal f ε t) t ∧
      ε * deriv (rangeAt f) t=a*signal f ε t:=by
  obtain ⟨a,ha,e⟩:=h.read ht
  refine ⟨a,ha,?_,?_⟩
  · rw [signal,mul_left_comm];exact e.const_mul ε
  rw [e.deriv,signal,mul_left_comm]

lemma Span.crossed (h:Span f) (d:Icc a b⊆Icc (72:ℝ) 1001)
    (ne:ε≠0) (w:Passage (signal f ε) a b t):
    Turn (rangeAt f) ε a b t:=by
  have c:ContinuousOn (fun t=>ε*rangeAt f t) (Icc a b):=by
    intro s hs
    obtain ⟨_,_,hd,_⟩:=h.velocity (d hs) ε
    exact hd.continuousAt.continuousWithinAt
  have g:=w.interior
  have i:Icc a t⊆Icc a b:=Icc_subset_Icc_right g.2.le
  have j:Icc t b⊆Icc a b:=Icc_subset_Icc_left g.1.le
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,e⟩:=h.velocity (d (Ioo_subset_Icc_self g)) ε
    exact (mul_eq_zero.mp (by rw [e,w.zero,mul_zero] : ε * deriv (rangeAt f) t=0)).resolve_left ne
  · intro s hs
    obtain ⟨_,ha,_,e⟩:=h.velocity (d (i (Ico_subset_Icc_self hs))) ε
    exact e.symm ▸ mul_pos ha (w.before s hs)
  · intro s hs
    obtain ⟨_,ha,_,e⟩:=h.velocity (d (j (Ioc_subset_Icc_self hs))) ε
    rw [e]
    exact mul_neg_of_pos_of_neg ha (w.after s hs)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (c.mono i)
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨_,ha,hd,_⟩:=h.velocity (d (i (Ioo_subset_Icc_self hs))) ε
    rw [hd.deriv]
    exact mul_pos ha (w.before s (Ioo_subset_Ico_self hs))
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (c.mono j)
  intro s hs
  rw [interior_Icc] at hs
  obtain ⟨_,ha,hd,_⟩:=h.velocity (d (j (Ioo_subset_Icc_self hs))) ε
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg ha (w.after s (Ioo_subset_Ioc_self hs))

end Drive
