module

public import ThreeBody.SpaceRarityJoinInterval

/-! # Isolating a real root and confirming irreducibility -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place.Strip
open Polynomial

def changes (a b d : ℤ) (f : Row) :=
  0<d ∧ 0≤a ∧ a≤b ∧ (bracket a a d f).2<0 ∧ 0<(bracket b b d f).1

lemma at_fraction {a d : ℤ} (ha : 0≤a) (hd : 0<d) :
    Contains a a d (a/d) := by
  have hp : 0<(d:ℝ) := Int.cast_pos.mpr hd
  have he : (a:ℝ)/d*d=a := div_mul_cancel₀ _ hp.ne'
  exact ⟨hd,div_nonneg (Int.cast_nonneg ha) hp.le,he.ge,he.le⟩

theorem root_between {a b d : ℤ} {f : Row} (ok : changes a b d f) :
    ∃ x, Contains a b d x ∧ evaluate x f=0 := by
  obtain ⟨hd,ha,hb,hl,hr⟩ := ok
  have hp : 0<(d:ℝ) := Int.cast_pos.mpr hd
  have hs : (a:ℝ)/d ≤ (b:ℝ)/d := div_le_div_of_nonneg_right (Int.cast_le.mpr hb) hp.le
  have ht : Continuous (fun x : ℝ => evaluate x f) := by
    simpa only [poly_value] using (Polynomial.continuous_aeval (A:=ℝ) (poly f))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hs ht.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨(bracket_le (at_fraction ha hd) f).2.trans (by exact_mod_cast hl.le),
      (Int.cast_nonneg hr.le).trans (bracket_le (at_fraction (ha.trans hb) hd) f).1⟩)
  exact ⟨x,⟨hd,(at_fraction ha hd).2.1.trans hx.1,(div_le_iff₀ hp).mp hx.1,
    (le_div_iff₀ hp).mp hx.2⟩,he⟩

lemma residues {p : ℕ} {K : Type} [Field K] [CharP K p] (x : K) (f : Row) :
    evaluate x (f.map (fun z => z%p))=evaluate x f := by
  induction f with
  | nil => rfl
  | cons i l ih =>
    have he := congrArg (fun a : ℤ => (a:K)) (Int.emod_add_mul_ediv i p)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero (R:=K) p,
      zero_mul,add_zero] at he
    rw [List.map_cons,evaluate,ih,show ((i%p:ℤ):K)=(i:K) from he,evaluate]

theorem irreducible_at {x : ℝ} {f : Row} (hc : f.headD 0≠0) (hx : evaluate x f=0)
    (hd : IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree=f.length-1) :
    Irreducible (poly f) ∧ (poly f).natDegree=f.length-1 := by
  have hn : poly f ≠ 0 := by
    intro hz
    have h₀ := poly_value 0 f
    rw [hz,map_zero] at h₀
    cases f with
    | nil => exact hc rfl
    | cons a l =>
      simp [evaluate] at h₀
      exact hc (show a=0 by exact_mod_cast h₀.symm)
  have he := minpoly.dvd ℚ x (show aeval x (poly f)=0 by rwa [poly_value])
  have hh := associated_of_dvd_of_natDegree_le he hn ((poly_bound f).trans hd.2.ge)
  exact ⟨hh.irreducible_iff.mp (minpoly.irreducible hd.1.isIntegral),
    le_antisymm (poly_bound f) (hd.2.ge.trans (natDegree_le_of_dvd he hn))⟩

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
