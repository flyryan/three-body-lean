import ApsisCircleChord

/-! The only missing value of the chord parameter would already make the vector constant. -/
namespace Three.ApsisCircle
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Filter Polynomial
variable {E : Type} [Field E] {c : ℝ →+* E} {x : E} {U : Ultrafilter State}


lemma scalar_resolvent (c : ℝ →+* E) (r : ℝ) (h b : V ℝ) :
    c ∘ Hodograph.resolvent 1 r h b=Hodograph.resolvent 1 (c r) (c ∘ h) (c ∘ b) := by
  rw [Hodograph.resolvent,Hodograph.resolvent,map_addv,smap,smap,map_cross,map_one]

lemma free {A : V E} {B H : V ℝ} {s : E} (a : ∀ d : V ℝ, A≠c ∘ d)
    (e : (1+s^2*((c ∘ H) ⋆₃ (c ∘ H))) • A =
      Hodograph.resolvent 1 s (c ∘ H) (Hodograph.resolvent 1 s (c ∘ H) (c ∘ B))) :
    ∀ r, s≠c r := by
  intro r g
  subst s
  let d := 1+r^2*(H ⋆₃ H)
  have n : d≠0 := by
    by_cases j : H=0
    · simp [d,j]
    have k := Umbilic.pos j
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (_root_.sq_nonneg _) k.le)).ne'
  have y : c d≠0 := (map_ne_zero c).mpr n
  apply a (d⁻¹ • Hodograph.resolvent 1 r H (Hodograph.resolvent 1 r H B))
  rw [smap,map_inv₀,scalar_resolvent,scalar_resolvent,←e]
  have g : c d=1+(c r)^2*((c ∘ H) ⋆₃ (c ∘ H)) := by
    rw [←map_dot,show d=1+r^2*(H ⋆₃ H) from rfl,map_add,map_one,map_mul,map_pow]
  rw [←g,inv_smul_smul₀ y]

end
end Three.ApsisCircle
