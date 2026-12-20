module

public import Bravo.Clock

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
  {a b c d e k s t T R u v l h r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
def signal (f:ℝ→Triple3) (ε:ℝ) (t:ℝ) := ε*S f t

lemma Span.root (h:Span f) (hi:i<33) (ht:t∈Icc (boundary i) (boundary (i+1)))
    (hz:signal f (sign i) t=0) :
    |offset i t|<0.955 ∧ sign i*C f t< -0.954:=by
  have z:S f t=0:=(mul_eq_zero.mp hz).resolve_left
    (by unfold sign; exact pow_ne_zero _ (by norm_num))
  obtain ⟨_,k⟩:=h.observed hi ht
  rw [z] at k
  exact k.center

lemma Span.down (h:Span f) (hi:i<33)
    (ht:t∈Icc (boundary i) (boundary (i+1))) (hz:signal f (sign i) t=0):
    ∃ d<0,HasDerivAt (signal f (sign i)) d t:=by
  have a:=duration hi ht
  have v:=(h.root hi ht hz).2
  have m:=mul_le_mul_of_nonneg_left v.le
    (le_trans (show (0:ℝ)≤0.38 by norm_num) (h.angular a))
  refine ⟨_,?_,(h.along a).const_mul _⟩
  have u:=abs_le.mp (h.small a)
  have j: sign i*perturb driftQ system f t≤0.004:=by
    rcases (tags h.inputs i).sign with e|e <;> rw [e] <;> linarith only [u.1,u.2]
  linarith only [m,h.angular a,j]

lemma tick (hi:i<33): boundary i < boundary (i+1):=
  increasing (show i≤33 by omega) (show i+1≤33 by omega) (Nat.lt_succ_self _)

lemma Span.portion (h:Span f) (hi:i<33) :
    ∃ t, Drive.Passage (signal f (sign i)) (boundary i) (boundary (i+1)) t:=by
  have d:=duration hi
  have w:=tick hi
  obtain ⟨_,l⟩:=h.observed hi (left_mem_Icc.mpr w.le)
  obtain ⟨_,r⟩:=h.observed hi (right_mem_Icc.mpr w.le)
  refine Drive.cross ?_ (fun t ht=>h.down hi ht) (l.startBound (start hi).1)
    (r.endBound (finish hi).1) w
  exact fun t ht=>((h.along (d ht)).const_mul _).continuousAt.continuousWithinAt

lemma Span.read (h:Span f) (ht:t∈Icc (67:ℝ) 200):
    ∃ a>0,HasDerivAt (rangeAt f) (a*S f t) t:=by
  have z:=h.trace.restrict ht
  have i:0<energyRoot system f t:=(state z).positive
  have w:0<rangeAt f t:=(state z).pos
  refine ⟨gm system/(rangeAt f t*energyRoot system f t),div_pos (gm_pos _) (mul_pos w i),?_⟩
  have a:HasDerivAt (rangeAt f) (⟪innerPos f t,innerVel f t⟫/rangeAt f t) t:=
    radial_rate (state z).pos (motion z).1
  have S_eq:S f t = energyRoot system f t*⟪innerPos f t,innerVel f t⟫/gm system := rfl
  rw [S_eq]
  have k:=gm_pos system
  convert a using 1
  field_simp

lemma Span.velocity (h:Span f) (ht:t∈Icc (67:ℝ) 200) (ε:ℝ) :
    ∃ a>0,HasDerivAt (fun t=> ε*rangeAt f t) (a*signal f ε t) t ∧
      ε * deriv (rangeAt f) t=a*signal f ε t:=by
  obtain ⟨a,ha,e⟩:=h.read ht
  refine ⟨a,ha,?_,?_⟩
  · rw [signal,mul_left_comm];exact e.const_mul ε
  rw [e.deriv,signal,mul_left_comm]

lemma Span.crossed (h:Span f) (d:Icc a b⊆Icc (67:ℝ) 200)
    (ne:ε≠0) (w:Drive.Passage (signal f ε) a b t):
    Drive.Turn (rangeAt f) ε a b t:=by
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

end Bravo
