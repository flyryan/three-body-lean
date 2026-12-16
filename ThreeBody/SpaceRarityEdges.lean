module

public import ThreeBody.SpaceRarityExclude

/-! # Four tests for all nonintegral parameter choices -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place

/-- Three affine evaluations and the exceptional corner certify the
whole projective boundary. The remaining implication is used only
on the stationary branch, at t = 0. -/
structure Edges {L : Type} [Field L] (b : Branch) (k i j h : L) : Prop where
  scale : (25:L)≠0
  base : norm k 0 1 i 1=0
  step : norm k 0 1 (i+1) 1≠0
  first : aux b k 0 1 i 1≠0
  last : aux b k 0 1 1 0≠0
  meet : thin k 1 j 1 0=0
  away : thin k 1 (j+1) 1 0≠0
  other : aux b k 1 j 1 0≠0
  pin : b=.still → thin k 1 0 h 1=0 ∧ thin k 1 0 (h+1) 1≠0 ∧
    aux .still k 1 0 0 1≠0 ∧ head k (wide k 1 0 h 1) (det k 1 0) ≠ 0

variable {b : Branch} {L K : Type} [Field L] [Field K] {k i j h : L}

theorem Edges.map (φ : L →+* K) (e : Edges b k i j h) :
    Edges b (φ k) (φ i) (φ j) (φ h) := by
  constructor
  · simpa only [map_ofNat] using ((map_ne_zero φ).mpr e.scale)
  · simpa only [map_norm,map_zero,map_one] using congrArg φ e.base
  · simpa only [map_norm,map_zero,map_one,map_add] using ((map_ne_zero φ).mpr e.step)
  · simpa only [map_aux,map_zero,map_one] using ((map_ne_zero φ).mpr e.first)
  · simpa only [map_aux,map_zero,map_one] using ((map_ne_zero φ).mpr e.last)
  · simpa only [map_thin,map_zero,map_one] using congrArg φ e.meet
  · simpa only [map_thin,map_zero,map_one,map_add] using ((map_ne_zero φ).mpr e.away)
  · simpa only [map_aux,map_zero,map_one] using ((map_ne_zero φ).mpr e.other)
  intro hb
  obtain ⟨a,c,d,f⟩ := e.pin hb
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [map_thin,map_zero,map_one] using congrArg φ a
  · simpa only [map_thin,map_zero,map_one,map_add] using ((map_ne_zero φ).mpr c)
  · simpa only [map_aux,map_zero,map_one] using ((map_ne_zero φ).mpr d)
  simpa only [map_head,map_wide,map_det,map_zero,map_one] using ((map_ne_zero φ).mpr f)

lemma Edges.line (e : Edges b k i j h) (y : L) : ¬ Meets b k 0 1 y 1 := by
  intro hm
  have hx : norm k 0 1 y 1 =
      norm k 0 1 i 1 + (y-i)*(norm k 0 1 (i+1) 1 - norm k 0 1 i 1) := by
    unfold norm wide
    ring
  rw [hm.1,e.base,zero_add,sub_zero] at hx
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right e.step)
  exact e.first (hy ▸ hm.2)

lemma Edges.edge (e : Edges b k i j h) (t : L) : ¬ Meets b k 1 t 1 0 := by
  intro hm
  have ht : thin k 1 t 1 0=0 := by
    have hx := hm.1
    simp only [norm,zero_pow (by decide : (3:ℕ)≠0),mul_zero,zero_sub,
      neg_eq_zero,one_pow,mul_one] at hx
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left e.scale)
  have hx : thin k 1 t 1 0 =
      thin k 1 j 1 0 + (t-j)*(thin k 1 (j+1) 1 0 - thin k 1 j 1 0) := by
    unfold thin
    ring
  rw [ht,e.meet,zero_add,sub_zero] at hx
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right e.away)
  exact e.other (hy ▸ hm.2)

lemma Edges.extra (e : Edges b k i j h) (hb : b=.still)
    (r : L) (hm : Meets .still k 1 0 r 1) :
    25*r^2*(head k (wide k 1 0 r 1) (det k 1 0))^2≠0 := by
  obtain ⟨a,c,d,f⟩ := e.pin hb
  have hr : r≠0 := fun hr => d (hr ▸ hm.2)
  have ht : thin k 1 0 r 1=0 := by
    have hx := hm.1
    simp only [norm,zero_pow (by decide : (4:ℕ)≠0),mul_zero,zero_mul,zero_sub,
      neg_eq_zero,one_pow,mul_one] at hx
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp
      ((mul_eq_zero.mp hx).resolve_right (pow_ne_zero 2 hr))).resolve_left e.scale)
  have hx : thin k 1 0 r 1 =
      thin k 1 0 h 1 + (r-h)*(thin k 1 0 (h+1) 1 - thin k 1 0 h 1) := by
    unfold thin
    ring
  rw [ht,a,zero_add,sub_zero] at hx
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right c)
  subst r
  exact mul_ne_zero (mul_ne_zero e.scale (pow_ne_zero 2 hr)) (pow_ne_zero 2 f)

lemma Edges.complete (e : Edges b k i j h) {p : ℕ}
    (hstrip : ∀ a : ℕ, a<p → ∀ t : L, Meets b k 1 t (a:L) 1 → b=.still ∧ t=0) :
    Excludes b k p :=
  ⟨e.line,fun he => e.last he.2,e.edge,hstrip,e.extra⟩

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
