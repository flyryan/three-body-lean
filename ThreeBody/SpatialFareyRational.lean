module

public import ThreeBody.SpatialFareyLeast

/-! # An exact rational witness of smallest denominator -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Segment
variable {A B C E i j x y : ℕ}

lemma represent (hq : 0≤q) : (q.num.natAbs:ℚ)/q.den=q := by
  rw [←Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq),q.num_div_den]

lemma frac (hb : 0<B) (he : 0<E) :
    (A:ℚ)/B≤(C:ℚ)/E ↔ A*E≤C*B := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

lemma valid (hp : 0≤p) (ho : p≤q) : Bounds p.num.natAbs p.den q.num.natAbs q.den := by
  refine ⟨p.den_pos,q.den_pos,(frac p.den_pos q.den_pos).mp ?_⟩
  rwa [represent hp,represent (hp.trans ho)]

lemma inside {z : ℚ} (hp : 0≤p) (ho : p≤q) (hu : p≤z) (hv : z≤q) :
    In p.num.natAbs p.den q.num.natAbs q.den z.num.natAbs z.den := by
  refine ⟨z.den_pos,(frac p.den_pos z.den_pos).mp ?_,(frac z.den_pos q.den_pos).mp ?_⟩
  · rwa [represent hp,represent (hp.trans hu)]
  rwa [represent (hp.trans hu),represent (hp.trans ho)]

def candidate (p q : ℚ) : ℚ :=
  let t := simplest p.num.natAbs p.den q.num.natAbs q.den
  (t.1:ℚ)/t.2

theorem candidate_ok (hp : 0≤p) (ho : p≤q) :
    (p≤candidate p q ∧ candidate p q≤q) ∧
    ∀ z : ℚ, p≤z → z≤q → (candidate p q).den≤z.den := by
  have h := minimum (valid hp ho)
  have t := h.contains
  have hl := (frac p.den_pos t.pos).mpr t.left
  have hr := (frac t.pos q.den_pos).mpr t.right
  rw [represent hp] at hl
  rw [represent (hp.trans ho)] at hr
  exact ⟨⟨hl,hr⟩,fun _ hu hv => (Box.denominator _ t.pos).trans
    (h.least (inside hp ho hu hv)).2⟩

def select (D : ℕ) (p q : ℚ) : Option ℚ :=
  if p≤q ∧ (candidate p q).den≤D then some (candidate p q) else none

theorem selected {z : ℚ} (hp : 0≤p) (ha : select D p q=some z) :
    p≤z ∧ z≤q ∧ z.den≤D := by
  rw [select] at ha
  split at ha
  case isFalse => contradiction
  rename_i h
  obtain rfl : candidate p q=z := Option.some.inj ha
  exact ⟨(candidate_ok hp h.1).1.1,(candidate_ok hp h.1).1.2,h.2⟩

theorem hit (hp : 0≤p) :
    (select D p q).isSome=true ↔ ∃ z : ℚ, p≤z ∧ z≤q ∧ z.den≤D := by
  constructor
  · intro ha
    cases h : select D p q with
    | none => simp [h] at ha
    | some z => exact ⟨z,selected hp h⟩
  rintro ⟨z,hu,hv,hd⟩
  have h := hu.trans hv
  simp only [select,ite_eq_left (And.intro h (((candidate_ok hp h).2 z hu hv).trans hd))]
  rfl

end Segment

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
