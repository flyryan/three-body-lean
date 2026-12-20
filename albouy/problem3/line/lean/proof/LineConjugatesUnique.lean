import LinePlacesFinal

/-! A derivation is determined on a finite extension by constants and the shape variable. -/
namespace Three.LineConjugates
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K R E : Type*} [Field K] [Field R] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


omit [CharZero E] [CharZero K] in
theorem vanishes (g : Param i s j) (l : Law T) (z : T s=0) (f : ∀ c, T (i c)=0) :
    ∀ y ∈ j.fieldRange, T y=0 := by
  let U := LineFlex.constants l
  have h : j.fieldRange ≤ U := LinePlaces.contained g z f
  exact fun _ h₁ => h h₁

omit [CharZero K] in
theorem unique (g : Param i s j) (u : FiniteDimensional j.fieldRange E)
    (l : Law D) (r : Law T) (z : D s=T s) (f : ∀ c, D (i c)=T (i c)) : D=T := by
  have y := vanishes g (l.minus r) (sub_eq_zero.mpr z) (fun c => sub_eq_zero.mpr (f c))
  let _ : FiniteDimensional j.fieldRange E := u
  funext x
  have e : AlgebraicOver j.fieldRange.subtype x := by
    obtain ⟨p,o,h⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=j.fieldRange) x
    rw [aeval_def] at h
    exact ⟨p,o,h⟩
  exact sub_eq_zero.mp (e.fixed (l.minus r) (fun c => y _ c.property))

end
end Three.LineConjugates
