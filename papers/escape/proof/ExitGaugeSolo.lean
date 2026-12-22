import ExitGaugeFrame

/-! A necessary condition for the mixed product with or without a coincident root. -/
namespace Three.ExitGauge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]


omit [CharZero E] [CharZero K] in
lemma mem (p : Param i s j) (a b h c q m X Y W : K) :
    numerator (i a) (i b) (i h) (i c) (i q) (i m) (i X) (i Y) (i W) s ∈ j.fieldRange := by
  have z (k : K) : i k∈j.fieldRange:=⟨_,p.base k⟩
  have t : s∈j.fieldRange:=⟨_,p.var⟩
  unfold numerator size crossTerm radius
  repeat' first | apply j.fieldRange.sub_mem | apply j.fieldRange.mul_mem |
    apply j.fieldRange.add_mem | apply j.fieldRange.neg_mem |
    apply j.fieldRange.pow_mem | exact t | apply z

variable [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]

theorem Frame.solo (p : Frame R i D s)
    (n : sep a b h ∨ (b= -a ∧ h=0 ∧ a≠0))
    (z : r^2=size (i a) (i b) (i h) s) (o : r≠0)
    (e : made D (numerator (i a) (i b) (i h) (i c) (i q) (i m)
      (i X) (i Y) (i W) s / r^3)) : W=0 := by
  obtain ⟨j,b₀,g⟩:=p.base
  have t:=primitive g b₀ p.law p.step p.fix z o (mem b₀ ..) e
  rcases n with u|⟨rfl,rfl,d⟩
  · exact ExitPair.required b₀ p.law p.step p.fix u t
  rw [map_zero,map_neg] at t
  exact ExitDouble.required b₀ p.law p.step p.fix d t

end
end Three.ExitGauge
