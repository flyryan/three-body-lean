import IsoEndsGaps

/-! Exclude the smaller root by a third-order obstruction. Extract order two at the other. -/
namespace Three.IsoEnds
noncomputable section
open LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoRead
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {H : E → E} {z L : E} {e l X Y : K}


variable [CharZero K] [CharZero E]

theorem large_half (u : Data P H z) (s : Large P H z L e)
    (b : Value P L (1/2)) : e+80=0 := by
  have a:=large_values u.vanish e
  obtain ⟨X,v,i⟩ := IsoTaylor.first u a b s (fun r w h => infinity_half r w (by linarith))
  have x : X=0 := by
    simp only [qᵢ,Row.indicial] at i
    linear_combination -i/3
  subst X
  obtain ⟨Y,y,_⟩ := quadratic_reading u a b s v i
    (fun r w h => infinity_half r (by linarith) h)
  have g := cube u a b s (by norm_num [Row.pole,qᵢ]) v y
  have k := obstruction u (by norm_num [Row.indicial,qᵢ]) g
  simp only [qᵢ,pᵢ,tᵢ,Row.pole,Row.indicial,Row.leading] at k
  linear_combination 2*k

theorem infinity (u : Data P H z) (s : Large P H z L e) (h : e+80≠0) :
    Value P L 2 ∧ Digit P H z L 2 (-2) := by
  rcases large_lead u s with b|b
  · have a := large_values u.vanish e
    obtain ⟨X,v,_⟩ := IsoTaylor.first u a b s infinity_two
    have g := IsoRead.square u a b s v
    refine ⟨b,divide u (by norm_num [qᵢ,Row.indicial]) g ?_⟩
    simp only [qᵢ,pᵢ,Row.indicial,Row.pole,Row.leading]
    ring
  exact (h (large_half u s b)).elim

end
end Three.IsoEnds
