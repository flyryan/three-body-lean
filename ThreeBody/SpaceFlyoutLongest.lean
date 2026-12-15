module

public import ThreeBody.SpaceFlyoutDiameter

/-! # A uniform diameter envelope and uniqueness of the outsider -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- The identity of the escaping body is not specified. -/
def AnyExit (D : Set ℝ) (f : ℝ → Triple3) :=
  Ejected D f ∨ Ejected D (Cycle.next f) ∨ Ejected D (Cycle.next (Cycle.next f))

/-- A lower bound on the diameter only. -/
def Linear (D : Set ℝ) (f : ℝ → Triple3) :=
  ∃ T c : ℝ, 0 < c ∧ Ici T ⊆ D ∧ ∀ t ≥ T, c*t ≤ diameter (f t)

lemma Ejected.linear (h : Ejected D f) : Linear D f := by
  obtain ⟨T,c,hc,hd,hp⟩ := h
  exact ⟨T,c,hc,hd,fun t ht => (hp t ht).trans (separation_le _)⟩

lemma linear_next : Linear D (Cycle.next f) ↔ Linear D f := by
  simp only [Linear,Cycle.next,diameter_next]

lemma AnyExit.linear (h : AnyExit D f) : Linear D f := by
  rcases h with ha|hb|hc
  · exact ha.linear
  · exact linear_next.mp hb.linear
  exact linear_next.mp (linear_next.mp hc.linear)

lemma diameter_end (H : Journey M e D f) (h : Short M e L)
    (i : ¬ Ejected D f) (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t)
    (hr : innerRadius (f t) ≤ L) :
    Detection.height (diameter (f t)-3*L) ≤
      Detection.height (diameter (f s)-2*L)+Detection.slope M*(t-s) :=
  (edge_height M hr).trans ((ceiling H h i hs ht hst).trans
    (add_le_add_left (height_le M L (f s)) _))

/-- Every pair of instants is covered, irrespective of which pair
is closest at the endpoints and of all intervening contacts. -/
theorem diameter_control (H : Journey M e D f) (h : Short M e L)
    (i : ¬ AnyExit D f) (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
    Detection.height (diameter (f t)-3*L) ≤
      Detection.height (diameter (f s)-2*L)+Detection.slope M*(t-s) := by
  rcases h.channel (H.laws _ ht) with ha|hb|hc
  · exact diameter_end H h (fun j => i (.inl j)) hs ht hst ha
  · simpa only [Cycle.next,diameter_next,Cycle.rate] using
      diameter_end (Cycle.journey_next H) (Cycle.short h)
        (fun j => i (.inr (.inl j))) hs ht hst hb
  simpa only [Cycle.next,diameter_next,Cycle.rate] using
    diameter_end (Cycle.journey_next (Cycle.journey_next H)) (Cycle.short (Cycle.short h))
      (fun j => i (.inr (.inr j))) hs ht hst hc

lemma cube_height (a : ℝ) : a^3 ≤ Detection.height a ^ 2 := by
  rcases le_total a 0 with ha|ha
  · exact (Odd.pow_nonpos (by decide : Odd 3) ha).trans (sq_nonneg _)
  rw [Detection.height,mul_pow,Real.sq_sqrt ha]
  exact le_of_eq (by ring)

theorem diameter_bound (H : Journey M e D f) (h : Short M e L)
    (i : ¬ AnyExit D f) (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
    (diameter (f t)-3*L)^3 ≤
      (Detection.height (diameter (f s)-2*L)+Detection.slope M*(t-s))^2 :=
  (cube_height _).trans (pow_le_pow_left₀ (Detection.height_nonneg _)
    (diameter_control H h i hs ht hst) 2)

lemma Exit.exclusive (h : Exit M D f L T v) :
    ¬ Ejected D (Cycle.next f) ∧ ¬ Ejected D (Cycle.next (Cycle.next f)) := by
  have stop (c U : ℝ) (hc : 0 < c) (hx : ∀ t ≥ U, c*t ≤ innerRadius (f t)) : False := by
    have he : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
    obtain ⟨t,ht,hu,hs⟩ := ((eventually_ge_atTop T).and
      ((eventually_ge_atTop U).and (he.eventually (eventually_gt_atTop L)))).exists
    exact hs.not_ge ((hx t hu).trans (h.pair_bound t ht))
  constructor
  · rintro ⟨U,c,hc,_,hx⟩
    exact stop c U hc (fun t ht => (hx t ht).trans (min_le_left _ _))
  rintro ⟨U,c,hc,_,hx⟩
  refine stop c U hc (fun t ht => (hx t ht).trans ?_)
  simp only [Cycle.next,Cycle.labels,innerRadius,pair,separation]
  rw [norm_sub_rev (f t).2.1 (f t).2.2]
  exact min_le_right _ _

end Ejection
end Tidal

end ThreeBody.Space
