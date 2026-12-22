import ExitLinkData

/-! A zero on the internal pair determines the diagonal combination on the third edge. -/
namespace Three.ExitLink
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic ExitIsolated ExitTwin
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}
  {Z : Test K} {b d : ℝ}


omit [IsAlgClosed K] in
lemma Linked.values (g : Linked P l e f b d) (m : Closed P k Z l e f)
    (z : Z.Z e f=0) (a : P.h e≠0) :
    Z.Z e l= -2*(k (P.dot l l)*ExitTwin.I (k b) (k d))*Z.x e ∧
    Z.Z f l= -2*(k (P.dot l l)*ExitTwin.J (k b) (k d))*Z.x f ∧
    ExitEqualClock.Fit (k (P.h e)) (k (P.dot l l)) (k b) (k d) (k (P.dot e l))
      (k (P.area e l)) (k (P.dot f l)) (k (P.area f l)) (Z.x l) (Z.x e) (Z.x f)
      := by
  obtain ⟨c,t,h⟩:=m
  rw [z,zero_add,g.first] at c
  rw [z,zero_add,g.second] at t
  simp only [map_mul,ExitTwin.I,ExitTwin.J,map_div₀,map_pow,map_add,map_sub,map_one,
    map_ofNat] at c t
  refine ⟨c,t,?_,?_,?_,?_,?_,(map_ne_zero k).mpr a⟩
  · rw [g.dot₁]; simp only [map_mul,map_div₀,map_neg,map_add,map_one,map_ofNat]
  · rw [g.area₁]; simp only [map_mul,map_div₀,map_neg,map_ofNat]
  · rw [g.dot₂]; simp only [map_mul,map_div₀,map_neg,map_sub,map_one,map_ofNat]
  · rw [g.area₂]; simp only [map_mul,map_div₀,map_ofNat]
  rw [c,t] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2:K) ≠ 0) ((map_ne_zero k).mpr g.len))
  unfold ExitTwin.I ExitTwin.J
  linear_combination -h

end
end Three.ExitLink
