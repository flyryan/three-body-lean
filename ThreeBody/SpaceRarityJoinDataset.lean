module

public import ThreeBody.SpaceRarityJoinEval
public import ThreeBody.SpaceRarityJoinView
public import ThreeBody.SpaceRarityJoinSize

/-! # Modular and real evaluations of a cleared polynomial -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

/-- Five input rows include one defining polynomial, three numerators
and their common denominator. -/
structure Dataset where
  defining : Place.Strip.Row
  share : Place.Strip.Row
  time : Place.Strip.Row
  angle : Place.Strip.Row
  denominator : Place.Strip.Row

namespace Dataset
open Polynomial
variable (D : Dataset)

noncomputable def formed (e : Expr) :=
  (ordinary ℤ[X]).form Polynomial.X (source D.share) (source D.time)
    (source D.angle) (source D.denominator) e

def modulus (i : ℕ) := sample i D.defining

def test (i : ℕ) (e : Expr) :=
  let z := D.modulus i
  let value := (residue z).form (number i) (sample i D.share) (sample i D.time)
    (sample i D.angle) (sample i D.denominator) e
  (value%z == 0)

theorem test_ok (e : Expr) (i : ℕ) (ok : D.test i e=true) :
    (source D.defining).eval (number i) ∣ (D.formed e).eval (number i) := by
  simp only [test,beq_iff_eq] at ok
  have he := (mapped (evalRingHom (number i))).follow (r:=Polynomial.X) (r':=number i)
    (show evalRingHom (number i) Polynomial.X = number i from eval_X)
    (show evalRingHom (number i) (source D.share) = sample i D.share from (sample_eq i _).symm)
    (show evalRingHom (number i) (source D.time) = sample i D.time from (sample_eq i _).symm)
    (show evalRingHom (number i) (source D.angle) = sample i D.angle from (sample_eq i _).symm)
    (show evalRingHom (number i) (source D.denominator) = sample i D.denominator
      from (sample_eq i _).symm) e
  have hm := (reduction (D.modulus i)).follow (Int.ModEq.refl (number i))
    (Int.ModEq.refl (sample i D.share)) (Int.ModEq.refl (sample i D.time))
    (Int.ModEq.refl (sample i D.angle)) (Int.ModEq.refl (sample i D.denominator)) e
  rw [←sample_eq]
  change D.modulus i ∣ evalRingHom (number i) (D.formed e)
  rw [formed,he]
  apply Int.modEq_zero_iff_dvd.mp
  apply hm.trans
  rw [Int.ModEq,ok,Int.zero_emod]

noncomputable def real (l : Place.Strip.Row) (r : ℝ) := Place.Strip.evaluate r l

lemma real_value {r w t d : ℝ} (hw : real D.share r = w*real D.denominator r)
    (ht : real D.time r = t*real D.denominator r)
    (hd : real D.angle r = d*real D.denominator r) (e : Expr) :
    aeval r ((D.formed e).map (Int.castRingHom ℚ)) =
      e.scalar r w t d*(real D.denominator r)^grade e := by
  let φ : ℤ[X] →+* ℝ := (aeval r : ℚ[X] →ₐ[ℚ] ℝ).toRingHom.comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hi (l : Place.Strip.Row) : φ (source l)=real l r := by
    change aeval r ((source l).map _) = _
    rw [source_poly,Place.Strip.poly_value]
    rfl
  have hx : φ Polynomial.X=r := by
    change aeval r ((Polynomial.X : ℤ[X]).map _)=_
    rw [map_X,aeval_X]
  exact ((mapped φ).follow hx ((hi _).trans hw) ((hi _).trans ht)
    ((hi _).trans hd) (hi D.denominator) e).trans (real_form _ _ _ _ _ _)

end Dataset
end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
