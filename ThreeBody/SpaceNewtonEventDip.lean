module

public import ThreeBody.SpaceNewtonEventGate

/-! # From unique local minima to connected subthreshold sets. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

/-- A simultaneous union in ordinary physical time. -/
def CloseTimes (F : ℝ → Triple3) (s e : ℝ) : Set ℝ :=
  {t | t ∈ Ioo s e ∧ ∃ p, distance F p t < 3/5}

lemma dip (hc : ContinuousOn (distance F p) (Icc s z)) (ht : t ∈ Ioo s z)
    (ha : 3/5 ≤ distance F p s) (hb : 3/5 ≤ distance F p z)
    (h : distance F p t < 3/5) :
    ∃ x ∈ Ioo s z, Visit F p x := by
  have hsz := (ht.1.trans ht.2).le
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsz) hc
  have hd := (hm (show t ∈ Icc s z from ⟨ht.1.le,ht.2.le⟩)).trans_lt h
  have hl : s < x := lt_of_le_of_ne hx.1 (fun he => (hd.trans_le ha).ne (by rw [he]))
  have hr : x < z := lt_of_le_of_ne hx.2 (fun he => (hd.trans_le hb).ne (by rw [he]))
  exact ⟨x,⟨hl,hr⟩,hd,hm.isLocalMin (Icc_mem_nhds hl hr)⟩

/-- The gate times and the unique labelled minimum in between. -/
structure Pass (F : ℝ → Triple3) (s e : ℝ) (p : Pair) (t : ℝ) : Prop where
  cont : ∀ q, ContinuousOn (distance F q) (Icc s e)
  left : Safe F s
  right : Safe F e
  here : t ∈ Ioo s e
  min : Visit F p t
  only : ∀ x ∈ Ioo s e, ∀ q, Visit F q x → q = p ∧ x = t

variable {q : Pair} (hp : Pass F s z p t)

include hp
lemma Pass.same (hx : x ∈ Ioo s z) (hd : distance F q x < 3/5) : q = p := by
  obtain ⟨u,hu,hv⟩ := dip (hp.cont q) hx (hp.left q) (hp.right q) hd
  exact (hp.only u hu q hv).1

lemma Pass.member : t ∈ CloseTimes F s z := ⟨hp.here,p,hp.min.1⟩

lemma Pass.gap (hx : x ∈ CloseTimes F s z) : distance F p x < 3/5 := by
  obtain ⟨hx,q,hq⟩ := hx
  rwa [hp.same hx hq] at hq

/-- Two separated dips would force two different local minima. -/
theorem Pass.interval : IsPreconnected (CloseTimes F s z) := by
  rw [isPreconnected_iff_ordConnected,ordConnected_iff]
  intro a ha b hb _ y hy
  have hs : s < y := ha.1.1.trans_le hy.1
  have he : y < z := hy.2.trans_lt hb.1.2
  refine ⟨⟨hs,he⟩,p,?_⟩
  by_contra! hf
  have hay : a < y := lt_of_le_of_ne hy.1 (fun e => (hp.gap ha).not_ge (by rwa [e]))
  have hyb : y < b := lt_of_le_of_ne hy.2 (fun e => (hp.gap hb).not_ge (by rwa [←e]))
  obtain ⟨u,hu,hU⟩ := dip ((hp.cont p).mono (Icc_subset_Icc le_rfl he.le))
    ⟨ha.1.1,hay⟩ (hp.left p) hf (hp.gap ha)
  obtain ⟨v,hv,hV⟩ := dip ((hp.cont p).mono (Icc_subset_Icc hs.le le_rfl))
    ⟨hyb,hb.1.2⟩ hf (hp.right p) (hp.gap hb)
  have h1 := (hp.only u ⟨hu.1,hu.2.trans he⟩ p hU).2
  have h2 := (hp.only v ⟨hs.trans hv.1,hv.2⟩ p hV).2
  exact (hu.2.trans hv.1).ne (h1.trans h2.symm)

end Newton

end ThreeBody.Space
