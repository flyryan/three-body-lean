module

public import ThreeBody.SpaceRarityExactDegree

/-! # A sign test by cumulative coefficients -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place.Strip
open Set

def below (b : ℤ) : Rows → Bool
  | [] => decide (b≤0)
  | a::l => decide (b≤0) && below (b+evaluate 0 a) l

lemma below_ok {b : ℤ} {l : Rows} (h : below b l) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    b+x*surface x 0 l≤0 := by
  induction l generalizing b with
  | nil =>
    rw [surface,mul_zero,add_zero]
    have hb : b≤0 := of_decide_eq_true h
    exact_mod_cast hb
  | cons a l ih =>
    simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
    have he := ih h.2
    have hd := map_evaluate (Int.castRingHom ℝ) 0 a
    rw [map_zero] at hd
    rw [Int.cast_add,show (↑(evaluate (0:ℤ) a):ℝ)=_ from hd] at he
    have hb : (b:ℝ)≤0 := by exact_mod_cast h.1
    rw [surface]
    have hu := hx.1
    have ht := sub_nonneg.mpr hx.2
    linear_combination x*he+(1-x)*hb

def constants (a : Row) := a.map fun i => [i]

lemma same (a : Row) (x : ℝ) : surface x 0 (constants a)=evaluate x a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [constants,List.map_cons,surface,evaluate,zero_mul,add_zero] at ih ⊢
    rw [ih]

theorem falls (a : Row) (h : below 0 (diff (constants a.tail))) :
    AntitoneOn (fun x : ℝ => evaluate x a) (Icc 0 1) := by
  cases a with
  | nil =>
    exact fun _ _ _ _ _ => le_rfl
  | cons i l =>
    have he (x : ℝ) : HasDerivAt (fun y => evaluate y (i::l))
        (surface x 0 (diff (constants l))) x := by
      simp_rw [←same (i::l)]
      exact surface_deriv 0 x [i] (constants l)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ => (he x).continuousAt.continuousWithinAt)
       (fun x _ => (he x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(he x).deriv]
    rw [interior_Icc] at hx
    have hs := below_ok h (Ioo_subset_Icc_self hx)
    rw [Int.cast_zero,zero_add] at hs
    exact nonpos_of_mul_nonpos_right hs hx.1

/-- It suffices to inspect the derivative of the tail and the constant coefficient. -/
theorem price_sign {b : ℤ} {a : Row} (hb : 0<b) (h : below 0 (diff (constants a.tail)))
    {r : ℝ} (hr : 0<r) (hu : r≤1) (hz : evaluate r (b::a)=0) {s : ℝ}
    (hs : 0<s) (hl : s≤1) : 0<evaluate s (b::a) ↔ s<r := by
  have hp : (0:ℝ)<b := by exact_mod_cast hb
  have ha := falls a h
  rw [evaluate] at hz ⊢
  constructor
  · intro he
    by_contra! hn
    have hv := ha ⟨hr.le,hu⟩ ⟨hs.le,hl⟩ hn
    have hw : evaluate r a<0 := neg_of_mul_neg_right (by linarith only [hz,hp]) hr.le
    linarith only [he,hz,mul_le_mul_of_nonneg_left hv hs.le,
      mul_le_mul_of_nonpos_right hn hw.le]
  intro he
  have hv := ha ⟨hs.le,hl⟩ ⟨hr.le,hu⟩ he.le
  have hw : evaluate r a<0 := neg_of_mul_neg_right (by linarith only [hz,hp]) hr.le
  linarith only [hz,mul_le_mul_of_nonneg_left hv hs.le,mul_lt_mul_of_neg_right he hw]

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
