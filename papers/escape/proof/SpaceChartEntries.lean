import SpaceMatchFinal

/-! Evaluate all thirteen entries of the polynomial differential obstruction. -/
namespace Three.SpaceChart
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead SpaceMatch
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


theorem entries (h : Match g₀ n α β γ θ K L f q)
    (a : at0 g₀ A A₀) (v : at0 g₀ C C₀) (b : at0 g₀ S (n*C₀)) (u : at0 g₀ η 0) :
    SpaceRows.Chart g₀ (row H α β γ θ K L f q S C A η) := by
  have o:at0 g₀ 2 2:=by simpa using at0.nat g₀ 2
  have t:at0 g₀ 3 3:=by simpa using at0.nat g₀ 3
  have i:at0 g₀ 4 4:=by simpa using at0.nat g₀ 4
  have w:at0 g₀ 6 6:=by simpa using at0.nat g₀ 6
  have r:=h.alpha.sub (i.mul h.beta)
  have m:=h.gamma.sub (b.div o (by norm_num))
  have y:=(a.mul u).div o (by norm_num)
  refine ⟨h.alpha,h.beta,h.gamma,h.theta,h.high,h.low,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [row]
  · convert (i.mul h.beta).sub (o.mul h.alpha) using 1;norm_num
  · convert (h.alpha.diff.add (r.mul h.alpha)).sub (o.mul h.theta) using 1;norm_num
  · convert (h.theta.diff.add (r.mul h.theta)).sub (i.mul h.beta) using 1;norm_num
  · convert h.alpha.sub (o.mul h.beta) using 1;norm_num
  · convert ((h.beta.diff.add (r.mul h.beta)).sub (w.mul h.beta)).add (o.mul h.theta) using 1
    norm_num
  · convert ((h.beta.mul h.high).sub m).sub (b.sub (v.mul h.slope)) using 1
    ring
  · convert ((((r.mul h.gamma).add (h.beta.mul h.low)).add m.diff).sub (t.mul m)).sub
      (y.sub (v.mul h.shift)) using 1
    ring

end
end Three.SpaceChart
