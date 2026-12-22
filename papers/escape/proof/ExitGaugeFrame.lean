import ExitTraceFinal

/-! The common finite base of all affine clocks. -/
namespace Three.ExitGauge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]


structure Frame (R : Type) [Field R] [Algebra R E] (i : K →+* E)
    (D : E → E) (s : E) : Prop where
  law : Law D
  step : D s=1
  fix : ∀ a,D (i a)=0
  base : ∃ j, Param i s j ∧ Base R j

omit [CharZero E] in
lemma Frame.divide (p : Frame R i D s) (k : K) (n : a≠0) :
    Frame R i (logD D (i a)) ((s+i k)/i a) := by
  obtain ⟨j,b,g⟩:=p.base
  have t : i a ≠ 0 := (_root_.map_ne_zero i).mpr n
  have l := logD_law p.law (i a)
  have d : logD D (i a) ((s+i k)/i a) = 1 := by
    rw [logD,div_eq_mul_inv,prodD p.law,LineResidue.inv p.law t,
      p.law.add,p.step,p.fix,p.fix]
    simp [t]
  have f : ∀ c,logD D (i a) (i c)=0 := by
    intro c
    rw [logD,p.fix,mul_zero]
  obtain ⟨u,m⟩:=LinePlaces.variable_map l d f
  refine ⟨l,d,f,u,m,?_⟩
  have w := LinePlaces.same b m
    (show s∈u.fieldRange by
      have e : s = (s+i k)/i a*i a-i k := by rw [div_mul_cancel₀ _ t,add_sub_cancel_right]
      exact e.symm ▸ u.fieldRange.sub_mem (u.fieldRange.mul_mem ⟨_,m.var⟩ ⟨_,m.base a⟩) ⟨_,m.base k⟩)
    (j.fieldRange.div_mem (j.fieldRange.add_mem ⟨_,b.var⟩ ⟨_,b.base k⟩) ⟨_,b.base a⟩)
  intro y
  rw [←w]
  exact g y

omit [CharZero E] [CharZero K] in
lemma Frame.restore (p : Frame R i D s) (n : a≠0) (e : made D x) :
    made (logD D (i a)) x := by
  obtain ⟨u,rfl⟩:=e
  have t : i a≠0:=(_root_.map_ne_zero i).mpr n
  refine ⟨u*(i a)⁻¹,?_⟩
  rw [logD,prodD p.law,LineResidue.inv p.law t,p.fix]
  simp [t,mul_left_comm (i a)]

omit [CharZero E] in
lemma Frame.translate (p : Frame R i D s) (k : K) : Frame R i D (s+i k) := by
  simpa only [map_one,div_one,show logD D 1=D by funext x;rw [logD,one_mul]] using
    p.divide k (one_ne_zero : (1:K)≠0)

end
end Three.ExitGauge
