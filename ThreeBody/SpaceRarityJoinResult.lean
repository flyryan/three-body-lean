module

public import ThreeBody.SpaceRarityJoinBound
public import ThreeBody.SpaceRarityJoinRoot

/-! # Deducing a real identity from modular evaluations -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Polynomial
variable {f g : ℤ[X]} {m n a b j : ℕ}

lemma divisible (hf : 0<f.natDegree) {k : ℤ} (hg : f.eval k ∣ g.eval k) :
    (f.eval k).natAbs ∣ (resultant f g).natAbs := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf.ne')
  apply Int.natAbs_dvd_natAbs.mpr
  have hh := congrArg (eval k) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at hh
  rw [← hh]
  exact dvd_add (dvd_mul_right _ _) (hg.trans (dvd_mul_right _ _))

theorem vanishes (hi : Irreducible (f.map (Int.castRingHom ℚ))) (hz : resultant f g=0) :
    f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
  have hd := resultant_map_map f g f.natDegree g.natDegree (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have he : resultant (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))=0 := by
    rw [natDegree_map_eq_of_injective hinj,natDegree_map_eq_of_injective hinj,hd,hz,map_zero]
  exact of_not_not (fun h => (resultant_eq_zero_iff.mp he).2
    (hi.coprime_iff_not_dvd.mpr h))

theorem transfer {r : ℝ} (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (hr : aeval r (f.map (Int.castRingHom ℚ))=0) {D : ℕ}
    (ha : Bound f (2^a)) (hb : Bound g (2^b)) (hm : f.natDegree ≤ m)
    (hn : g.natDegree ≤ n) (hj : m+n ≤ 2^j)
    (hmod : D ∣ (resultant f g).natAbs)
    (hbig : 2^(j*(m+n) + b*m + a*n) < D) :
    aeval r (g.map (Int.castRingHom ℚ))=0 := by
  have hz : resultant f g=0 := by
    by_contra hc
    have hp := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hmod
    exact (not_lt.mpr (hp.trans (weight ha hb hm hn hj))) hbig
  obtain ⟨z,hz⟩ := vanishes hi hz
  rw [hz,map_mul,hr,zero_mul]

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
