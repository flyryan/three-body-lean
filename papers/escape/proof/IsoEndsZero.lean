import IsoEndsInfinity

/-! Cubic readings at the two possible leading values at zero. -/
namespace Three.IsoEnds
noncomputable section
open LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoRead
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {H : E → E} {z L : E} {e l X Y : K}


variable [CharZero K] [CharZero E]

theorem high (u : Data P H z) (s : SmallEnd P H z L e)
    (b : Value P L 16) :
    ∃ X : K, Value P ((L-P.i 16)/z) X ∧
      Value P ((L-approx P 16 X z)/z^2) (2*e) ∧
      Digit P H z L 3 (1+e*X/16) := by
  have a := small_values u.vanish
  obtain ⟨X,v,i⟩ := IsoTaylor.first u a b s
    (fun r _ h => zero_high r (by linarith) h.ne)
  obtain ⟨Y,y,t⟩ := quadratic_reading u a b s v i
    (fun r w h => zero_high r h w.ne')
  have k : Y=2*e := by
    simp only [Row.pole,Row.indicial,Row.leading,q₀,p₀] at t
    linear_combination t/8
  subst Y
  have g := cube u a b s (by norm_num [Row.pole,q₀]) v y
  refine ⟨X,v,y,divide u (by norm_num [q₀,Row.indicial]) g ?_⟩
  simp only [q₀,p₀,t₀,Row.indicial,Row.pole,Row.leading]
  ring

theorem low (u : Data P H z) (s : SmallEnd P H z L e)
    (b : Value P L (8/3)) :
    Value P ((L-P.i (8/3))/z) 0 ∧
      Value P ((L-approx P (8/3) 0 z)/z^2) ((3*e-40)/39) ∧
      Digit P H z L 3 (-11/9) := by
  have a := small_values u.vanish
  obtain ⟨X,v,i⟩ := IsoTaylor.first u a b s
    (fun r w h => zero_low r w (by linarith))
  have j : X=0 := by
    simp only [Row.indicial,q₀] at i
    linear_combination i/40
  subst X
  obtain ⟨Y,y,t⟩ := quadratic_reading u a b s v i
    (fun r w h => zero_low r (by linarith) h)
  have k : Y=(3*e-40)/39 := by
    simp only [Row.pole,Row.indicial,Row.leading,q₀,p₀] at t
    linear_combination 3*t/104
  subst Y
  have g := cube u a b s (by norm_num [Row.pole,q₀]) v y
  refine ⟨v,y,divide u (by norm_num [q₀,Row.indicial]) g ?_⟩
  simp only [q₀,p₀,t₀,Row.indicial,Row.pole,Row.leading]
  ring

end
end Three.IsoEnds
