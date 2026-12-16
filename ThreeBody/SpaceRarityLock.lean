module

public import ThreeBody.SpaceRarityBracket

/-! # Strict bounds on the recovered mass ratio -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice

/-- Strict rational bounds on the actual mass ratio. -/
def confines (A : Band) (l u den : ℕ) :=
  decide ((l:ℤ)*A.hi<11*den*Band.unit ∧ 11*den*Band.unit<(u:ℤ)*A.lo)

lemma ratio_bound {A : Band} {l u den : ℕ} {k t : ℝ} (h : Zone k t)
    (hr : A.contains (location k t)) (hd : 0<den) (hc : confines A l u den=true) :
    l/(den:ℝ)<reading k t ∧ reading k t<u/(den:ℝ) := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hc
  have hl' : (l:ℝ)*A.hi<11*den*Band.unit := by exact_mod_cast hl
  have hu' : (11:ℝ)*den*Band.unit<u*A.lo := by exact_mod_cast hu
  have hd' : (0:ℝ)<den := by exact_mod_cast hd
  rw [reading,div_lt_div_iff₀ hd' h.pressure.1,div_lt_div_iff₀ h.pressure.1 hd']
  constructor
  · apply lt_of_mul_lt_mul_right _ Band.unit_pos.le
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg l)).trans_lt hl'
  apply lt_of_mul_lt_mul_right _ Band.unit_pos.le
  rw [mul_assoc (u:ℝ)]
  exact hu'.trans_le (mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg u))

theorem Patch.inside {K : Band} {k : ℝ} {s : Bool} {p : Patch} {l u den : ℕ}
    (hk : 1<k) (hk' : K.contains k) (hp : p.crosses K s=true)
    (hd : 0<den) (hc : confines (p.image K) l u den=true) :
    ∃ t, zero k (eqn s) t ∧
      l/(den:ℝ)<reading k t ∧ reading k t<u/(den:ℝ) := by
  obtain ⟨t,ht,he⟩ := hits hk hk' hp
  exact ⟨t,ht,ratio_bound ht.1.toZone he hd hc⟩

end Arc.Slice

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
