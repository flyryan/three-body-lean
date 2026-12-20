import LineMomentScale

/-! Recover the absolute mass-independent tests from an arbitrary harmonic symmetric triple. -/
namespace Three.LineMoment
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall
variable {K E : Type*} [Field K] [Field E] [CharZero E] {P : LineValue.Point K E} {H : E → E} {z : E} {n : ℕ} {B : Fin (n+1) → E} {a b c d e f : K}

theorem side (t : Near P H z B a (a/2) a d e f) (g : a≠0) :
    Side P H z (fun j => P.i a⁻¹ * B j) (a⁻¹^2*d) (a⁻¹^2*e) (a⁻¹^2*f) := by
  have n := (map_ne_zero_iff _ P.i.injective).mpr g
  have r : 1+z≠0 := (P.one.add t.site.vanish).ne (by simp)
  have w := scale t a⁻¹
  unfold Side sideP sideQ sideMean
  unfold sideNumerator sidePotential sideExpected at w
  convert w using 1 <;> simp only [map_div₀,map_ofNat,map_inv₀] <;> field_simp <;> ring

theorem far (t : Outer P H z B a (a/2) a d e f) (g : a≠0) :
    Far P H z (fun j => P.i a⁻¹ * B j) (a⁻¹^2*d) (a⁻¹^2*e) (a⁻¹^2*f) := by
  have n := (map_ne_zero_iff _ P.i.injective).mpr g
  have r : 1-z≠0 := (P.one.sub t.site.vanish).ne (by simp)
  have w := scale t a⁻¹
  unfold Far farP farQ farMean
  unfold farNumerator farPotential farExpected at w
  convert w using 1 <;> simp only [map_div₀,map_ofNat,map_inv₀] <;> field_simp <;> ring

end
end Three.LineMoment
