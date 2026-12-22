import LineWallMean

/-! Local coefficient tests at orders three and four. Lower terms are logarithmic derivatives. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

theorem At.balance (l : At P H z)
    (u : Silent P H (x/z^k)) (v : Silent P H (y/z^k))
    (w : Value P W 1) (t : r ∈ P.S)
    (j : W*(x-y) = z^k*(P.i a+z*r)) : a = 0 := by
  have e : Value P (z*r) 0 := by
    apply Value.small.mpr
    obtain ⟨s,g,h⟩ := Value.small.mp l.vanish
    exact ⟨s*r,P.S.mul_mem g t,by rw [h,mul_assoc]⟩
  have d := (P.const a).add e
  rw [add_zero] at d
  have g : W*(x/z^k-y/z^k)=P.i a+z*r := by
    rw [←sub_div,←mul_div_assoc,j,mul_div_cancel_left₀ _ (pow_ne_zero _ l.nz)]
  exact (u.sub l.law v).read l (by simpa only [div_one] using w.reduce one_ne_zero d g)

theorem At.read3 [CharZero K] (l : At P H z) (u : Silent P H (x/z^3)) (w : Value P W 1)
    (a b c : K) (t : r ∈ P.S)
    (j : W*(x-(P.i a*z + P.i b*z^2))=z^3*(P.i c+z*r)) : c=0 := by
  refine l.balance u ?_ w t j
  rw [add_div]
  have y := l.low 3 1 (by decide) a
  rw [pow_one] at y
  exact y.add l.law (l.low 3 2 (by decide) b)

theorem At.read4 [CharZero K] (l : At P H z) (u : Silent P H (x/z^4)) (w : Value P W 1)
    (a b c d : K) (t : r ∈ P.S)
    (j : W*(x-(P.i a*z + P.i b*z^2 + P.i c*z^3))=z^4*(P.i d+z*r)) : d=0 := by
  refine l.balance u ?_ w t j
  rw [add_div,add_div]
  have y := l.low 4 1 (by decide) a
  rw [pow_one] at y
  exact (y.add l.law (l.low 4 2 (by decide) b)).add l.law (l.low 4 3 (by decide) c)

end
end Three.LineWall
