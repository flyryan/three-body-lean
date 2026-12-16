module

public import ThreeBody.SpaceRarityDigits

/-! # Two changes of sign of the same degree-twenty-nine polynomial -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Polynomial
variable {d a b c x : ℝ}

/-- The same certificate in the physical heavy-to-pair ratio. -/
def thresholdPoly : ℚ[X] := exchange (Place.Strip.poly Certificate.transition)

lemma threshold_value (hx : x≠0) :
    aeval x thresholdPoly=x^(Place.Strip.poly Certificate.transition).natDegree*
      Place.Strip.evaluate (11/x) Certificate.transition := by
  let p := Place.Strip.poly Certificate.transition
  rw [←Place.Strip.poly_value,aeval_eq_sum_range (11/x),thresholdPoly,exchange,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def,map_mul,map_pow,map_ofNat]
  have h₂ : i≤p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  change _=x^p.natDegree*((algebraMap ℚ ℝ) (p.coeff i)*(11/x)^i)
  conv_rhs => lhs; rw [←Nat.sub_add_cancel h₂,pow_add]
  simp only [div_pow]
  dsimp only [p]
  field_simp

theorem at_cut (h : Diagram d a b c) : aeval d thresholdPoly=0 := by
  obtain ⟨r,j⟩ := exists_break
  have h₁ : Diagram (11/r) a b c := ⟨j.bounds,h.special,fun hk => j.short_iff hk⟩
  rw [(h.unique h₁).1,threshold_value (by have := j.positive; positivity),
    div_div_cancel₀ (by norm_num),j.algebraic,mul_zero]

theorem above (h : Diagram d a b c) (hx : 11<x) :
    0<aeval x thresholdPoly ↔ d<x := by
  obtain ⟨r,j⟩ := exists_break
  have he : Diagram (11/r) a b c := ⟨j.bounds,h.special,fun hk => j.short_iff hk⟩
  have hp : 0<x := by linarith
  rw [(h.unique he).1,threshold_value hp.ne',mul_pos_iff_of_pos_left (by positivity),
    j.sign (by positivity) ((div_le_iff₀ hp).mpr (by linarith)),div_lt_iff₀ hp,
    div_lt_iff₀ j.positive,mul_comm r]

lemma conjugates : 0<aeval (2/3:ℝ) thresholdPoly ∧ aeval (1:ℝ) thresholdPoly<0 := by
  have h₁ : 0<Place.Strip.evaluate (11/(2/3:ℚ)) Certificate.transition := by decide +kernel
  have h₂ : Place.Strip.evaluate (11/(1:ℚ)) Certificate.transition<0 := by decide +kernel
  rw [←Rat.cast_pos (K:=ℝ)] at h₁
  have hj := (Rat.cast_lt (K:=ℝ)).mpr h₂
  have he (x : ℚ) : (↑(Place.Strip.evaluate (11/x) Certificate.transition):ℝ)=
      Place.Strip.evaluate (11/(x:ℝ)) Certificate.transition := by
    simpa only [map_div₀,map_ofNat,Rat.coe_castHom] using
      Place.Strip.map_evaluate (Rat.castHom ℝ) (11/x) Certificate.transition
  rw [he,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at h₁
  rw [he,Rat.cast_one,Rat.cast_zero] at hj
  rw [threshold_value (by norm_num),threshold_value (by norm_num)]
  exact ⟨mul_pos (by positivity) h₁,mul_neg_of_pos_of_neg (by positivity) hj⟩

lemma nonzero : thresholdPoly≠0 := by
  intro h
  have hp := conjugates.1
  rw [h,map_zero] at hp
  exact (lt_irrefl _ hp)

theorem threshold_degree : thresholdPoly.natDegree=29 := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  have hi := natDegree_le_of_dvd (minpoly.dvd ℚ d (at_cut h)) nonzero
  rw [h.degree.2] at hi
  exact le_antisymm ((exchange_bound _).trans ((Place.Strip.poly_bound _).trans
    (by rw [Certificate.counts.1]))) hi

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
