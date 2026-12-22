import LineForceOuter

/-! Pass the Newtonian first-order system through the binary order and resonance tests. -/
namespace Three.LineForce
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {s z A B x : E} {a b c : K}


variable {d g j c₃ q₃ Y : K} {U V : E}

omit [CharZero K] in
theorem residual (l : Law D) (h : D s=1) (n : s ≠ 0) (m : 1+s≠0) (dz : D z=1)
    (u : Data P (logD D z) z)
    (t : LineTrial.Jet P z (z^2*turn (P.i a) (P.i b) (P.i c) s)
        (z^3*fieldQ (P.i a) (P.i b) (P.i c) s) U V d g j c₃ q₃) :
    Value P (z^3*LineBalance.first (P.i a) (P.i b) (P.i c) s) 0 := by
  obtain ⟨v,w⟩ := t.leading u.vanish
  have eq : z^3*LineBalance.first (P.i a) (P.i b) (P.i c) s =
      2*logD D z (z^2*turn (P.i a) (P.i b) (P.i c) s) -
      4*(z^2*turn (P.i a) (P.i b) (P.i c) s) -
      z^3*fieldQ (P.i a) (P.i b) (P.i c) s := by
    rw [logD,prodD l,rate l h n m (fixed u a) (fixed u b) (fixed u c),sq,prodD l,dz,fieldQ]
    ring
  rw [eq]
  have four : Value P 4 4 := by simpa using P.nat 4
  exact adjust ((((LineBinary.two P).mul (u.quiet.small _ v.reg)).sub (four.mul v)).sub w) (by ring)

theorem test (l : Law D) (h : D s=1) (n : s ≠ 0) (m : 1+s≠0) (dz : D z=1)
    (u : Data P (logD D z) z)
    (t : LineTrial.Jet P z (z^2*turn (P.i a) (P.i b) (P.i c) s)
        (z^3*fieldQ (P.i a) (P.i b) (P.i c) s) U V d g j c₃ q₃)
    (sys : LineValue.System D x A B (LineBalance.first (P.i a) (P.i b) (P.i c) s)
      (turn (P.i a) (P.i b) (P.i c) s))
    (eq : 4*d*Y=2*g^2-7*d*j) :
    (∃ X : K, Reading P (logD D z) z (z*B) (2*d) X ((2*d*j-g*X-2*g^2)/d)) ∨
    witness d g j c₃ q₃ = 0 ∧ Reading P (logD D z) z (z*B) (d/2) (-g) Y := by
  apply t.read u (scaled l h n m (fixed u _) (fixed u _) (fixed u _) dz sys) eq
  exact LineBinary.dichotomy u sys l dz (t.leading u.vanish).1
    (residual l h n m dz u t) t.nonzero

end
end Three.LineForce
