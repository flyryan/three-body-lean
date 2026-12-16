module

public import ThreeBody.SpaceRarityJoinBudget

/-! # A finite certificate for the critical equations over the reals -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

open Polynomial

namespace Dataset

/-- One height estimate suffices for a whole list of polynomial equations. -/
structure Evidence (D : Dataset) (rows : List Expr) : Prop where
  ready : Irreducible (Place.Strip.poly D.defining)
  positive : 0<(Place.Strip.poly D.defining).natDegree
  checked : ∃ (s : Sizes) (l : List ℕ) (n : ℕ), D.measured s=true ∧
    (∀ e ∈ rows, s.work e ≤ n) ∧ n < (D.joint l).log2 ∧ ∀ i ∈ l, D.passes rows i=true

variable {D : Dataset} {rows : List Expr} {r w t d : ℝ}

theorem Evidence.apply (A : D.Evidence rows) (hr : Place.Strip.evaluate r D.defining=0)
    (hw : real D.share r = w*real D.denominator r)
    (ht : real D.time r = t*real D.denominator r)
    (hd : real D.angle r = d*real D.denominator r)
    (hn : real D.denominator r ≠ 0) {e : Expr} (he : e ∈ rows) :
    e.scalar r w t d = 0 := by
  obtain ⟨hi,hp,s,l,n,hs,hb,hl,hc⟩ := A
  have hx : 0<(source D.defining).natDegree := by
    rw [←natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) _,source_poly]
    exact hp
  have hy : Irreducible ((source D.defining).map (Int.castRingHom ℚ)) := by
    rwa [source_poly]
  have hz : aeval r ((source D.defining).map (Int.castRingHom ℚ))=0 := by
    rwa [source_poly,Place.Strip.poly_value]
  have hq : 2^(s.work e)<D.joint l := by
    have hv := (hb e he).trans_lt hl
    have hu : 0<D.joint l := Nat.lt_of_le_of_lt (Nat.zero_le _) (hv.trans_le (Nat.log2_le_self _))
    exact (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hv).trans_le
      ((Nat.le_log2 hu.ne').mp le_rfl)
  obtain ⟨hf,hg⟩ := assessed hs e
  have hu := transfer hy hz hf.2 hg.2 hf.1 hg.1 (to_width _)
    (joint_dvd hx hc he) hq
  rw [real_value D hw ht hd] at hu
  exact (mul_eq_zero.mp hu).resolve_right (pow_ne_zero _ hn)

end Dataset
end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
