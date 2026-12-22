import IsoEquationEnds

/-! A row valid both at a finite smooth point and at the simple zeros of the leading coefficient. -/
namespace Three.IsoEquation
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoEnds LineBranch LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


def finiteRow (e R w t U : E) : Row E :=
  ⟨R^4*U, -(R^4*U)+R^3*t, 0, -R^2*(R^2-1)*(R^3-8)*t,
    -(3*R^6+(e+32)*R^3-48*R)*w*t, 2*(R^2-1)*(R^3-8)^2*w*t⟩

theorem finite_eq {e w t U : E} (l : Law D) (g : D w=1) (s : Sol D R b e)
    (a : w*U=(R^2-1)*t) :
    (finiteRow e R w t U).op (logD D w) b=0 := by
  simp only [Row.op,finiteRow,logD,prodD l,g]
  unfold Sol polynomial at s
  linear_combination w*t*s + b*R^4*w*D (D b)*a

theorem finite_values {w t U : E} {r y a : K}
    (f : Value P R r) (v : Value P w 0) (k : Value P t y) (j : Value P U a) (e : K) :
    Values P (finiteRow (P.i e) R w t U) (finiteRow e r 0 y a) := by
  have d := (f.pow 4).mul j
  have n := (f.pow 2).sub P.one
  have h : Value P (R^3-8) (r^3-8) := by simpa only [Nat.cast_ofNat] using (f.pow 3).sub (P.nat 8)
  refine ⟨d,d.neg.add ((f.pow 3).mul k),P.zero,(((f.pow 2).neg.mul n).mul h).mul k,?_,?_⟩
  · have q:=(((P.nat 3).mul (f.pow 6)).add (((P.const e).add (P.nat 32)).mul (f.pow 3))).sub
      ((P.nat 48).mul f)
    simpa only [finiteRow,Nat.cast_ofNat] using (q.neg.mul v).mul k
  · simpa only [finiteRow,Nat.cast_ofNat] using ((((P.nat 2).mul n).mul (h.pow 2)).mul v).mul k

end
end Three.IsoEquation
