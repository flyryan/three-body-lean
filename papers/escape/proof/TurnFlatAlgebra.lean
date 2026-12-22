import TurnFlatFrame

/-! Congruence calculus for the three-term expansions. -/
namespace Three.TurnFlat
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}
open TurnDiff TurnJet


namespace Flat
omit [CharZero K] [CharZero E] in
lemma add (r : Flat P z x a) (s : Flat P z y c) :
    Flat P z (x+y) (a+c) :=
  ⟨by rw [map_add];exact r.cmp.add s.cmp⟩

omit [CharZero K] [CharZero E] in
lemma sub (r : Flat P z x a) (s : Flat P z y c) :
    Flat P z (x-y) (a-c) :=
  ⟨by rw [map_sub];exact r.cmp.sub s.cmp⟩

omit [CharZero K] [CharZero E] in
lemma mul (r : Flat P z x a) (s : Flat P z y c) :
    Flat P z (x*y) (a*c) :=
  ⟨by rw [map_mul];exact r.cmp.mul s.cmp⟩

omit [CharZero K] [CharZero E] in
lemma sq (r : Flat P z x a) :
    Flat P z (x^2) (a^2) :=
  ⟨by rw [map_pow];exact r.cmp.sq⟩

omit [CharZero K] [CharZero E] in
lemma div (r : Flat P z x a) (s : Flat P z y c) (u : Data P H z) (n : c≠0) :
    Flat P z (x/y) (a/c) :=
  ⟨by rw [map_div₀];exact r.cmp.div s.cmp (s.value u) (P.const c) n n⟩

theorem deriv (r : Flat P z x a) (u : Data P H z) :
    Flat P z (H x) 0 := by
  have k:=r.cmp.deriv u (pow_ne_zero 2 u.nz)
  rw [u.fixed] at k
  exact ⟨by rw [map_zero];exact k⟩

end Flat

end
end Three.TurnFlat
