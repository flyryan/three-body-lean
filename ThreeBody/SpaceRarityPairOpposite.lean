module

public import ThreeBody.SpaceRarityPairSecond
public import ThreeBody.SpaceRarityPairTower

/-! # An embedding that negates the sign of the squared imbalance -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Place.Strip

variable {r s : ℝ}

/-- The square of the imbalance of the two lighter shares. -/
def deltaSq {K : Type} [Field K] (u : K) : K :=
  (4*(Place.Strip.evaluate u V / Place.Strip.evaluate u U) - 3)⁻¹

lemma send_row {K : Type} [Field K] [Algebra ℚ K] (f : K →ₐ[ℚ] ℝ) (u : K) (p : Row) :
    f (Place.Strip.evaluate u p) = Place.Strip.evaluate (f u) p := by
  induction p with
  | nil => simp [Place.Strip.evaluate]
  | cons i l ih => rw [Place.Strip.evaluate,map_add,map_intCast,map_mul,ih,Place.Strip.evaluate]

lemma send_delta {K : Type} [Field K] [Algebra ℚ K] (f : K →ₐ[ℚ] ℝ) (u : K) :
    f (deltaSq u) = deltaSq (f u) := by
  unfold deltaSq
  rw [map_inv₀,map_sub,map_mul,map_div₀,send_row,send_row,map_ofNat,map_ofNat]

theorem opposite (hr : Place.Strip.evaluate r P=0) :
    ∃ σ : ℚ⟮r⟯ →ₐ[ℚ] ℝ, σ (deltaSq (AdjoinSimple.gen ℚ r)) < 0 := by
  obtain ⟨s,hs,hu,hv⟩ := second_root
  have hh : minpoly ℚ r = minpoly ℚ s := by
    have ha : Polynomial.aeval r (Place.Strip.poly P) = 0 := by rwa [Place.Strip.poly_value]
    have hb : Polynomial.aeval s (Place.Strip.poly P) = 0 := by rwa [Place.Strip.poly_value]
    exact (minpoly.eq_of_irreducible irreducible ha).symm.trans
      (minpoly.eq_of_irreducible irreducible hb)
  have h := (root_degree hr).1
  let σ := ℚ⟮s⟯.val.comp (minpoly.algEquiv h hh).toAlgHom
  refine ⟨σ,?_⟩
  have he : σ (AdjoinSimple.gen ℚ r) = s :=
    congrArg ℚ⟮s⟯.val (minpoly.algEquiv_apply h hh)
  rw [send_delta,he,deltaSq]
  rw [← one_div]
  exact div_neg_of_pos_of_neg one_pos (by linarith only [div_neg_of_pos_of_neg hv hu])

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
