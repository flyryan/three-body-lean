import TurnLeadingDirection

/-! Extract any row of a first-order system after division by a common dominant term. -/
namespace Three.TurnLeading
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W : E} {n : ℕ} {l i j : K}


omit [CharZero K] [CharZero E] in
theorem row {A B C F Z : E} {d f v : K}
    (vx : Read P H W x l i) (vy : Value P (y/W) j) (vz : Value P (Z/W) v)
    (a₁ : Value P A a) (b₁ : Value P B c) (c₁ : Value P C d) (f₁ : Value P F f)
    (s : A*H x = B*x + C*y + F*Z) : a*(l*i)=c*i+d*j+f*v := by
  have k:=(a₁.mul vx.dot)
  have r:=((b₁.mul vx.val).add (c₁.mul vy)).add (f₁.mul vz)
  simp only [←mul_div_assoc,←add_div] at k r
  rw [s] at k
  exact k.unique r

omit [CharZero K] [CharZero E] in
theorem scalar {A B F Z : E} {f v : K}
    (vx : Read P H W x l i) (vz : Value P (Z/W) v)
    (a₁ : Value P A a) (b₁ : Value P B c) (f₁ : Value P F f)
    (s : A*H x = B*x + F*Z) : a*(l*i)=c*i+f*v := by
  have k:=(a₁.mul vx.dot)
  have r:=(b₁.mul vx.val).add (f₁.mul vz)
  simp only [←mul_div_assoc,←add_div] at k r
  rw [s] at k
  exact k.unique r

theorem one_bound (u : Data P H z) (a : Value P x 0)
    (test : ∀ (W : E) (q : ℚ), 0<q → q<n → W≠0 →
      Value P (z^n/W) 0 → Read P H W x q 1 → False) :
    x/z^n ∈ P.S := by
  by_contra t
  obtain ⟨q,g,l,v,h⟩:= early u a t
  exact test x q g l v.nz h (v.read u (by rw [div_self v.nz];exact P.one))

end
end Three.TurnLeading
