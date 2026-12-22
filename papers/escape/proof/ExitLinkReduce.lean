import ExitLinkDiagonal

/-! Combine the two readings on a common product of radicals. -/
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


theorem reduce (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r P.pos P.heights)
    (t : ThreeEdges P l e f) (g : Linked P l e f b d) (m : Closed P k Z l e f)
    (z : Z.Z e f=0) (root : r e=r f)
    (u : made D (P.term k i s r Z e l+P.term k i s r Z f l)) :
    Z.Z e l=0 ∧ Z.Z f l=0 := by
  obtain ⟨v,w,c⟩:=g.values m z (t.heights e)
  obtain ⟨pos,op⟩:=g.doublet
  have st : P.step f l=P.h e*d := by
    rw [←g.shift,Diagram.step,Diagram.step,pos]
  have bn : b≠0 := (mul_ne_zero_iff.mp (g.height ▸ t.heights l : P.h e*b≠0)).2
  have dn : d≠0 := by
    intro y
    exact t.iso e t.le (sub_eq_zero.mp (show P.pos l-P.pos e=0 by
      rw [←show P.step e l=P.pos l-P.pos e from rfl,g.shift,y,mul_zero]))
  have se:=extend_sep k (diff_height (one_ne_zero : (1:ℝ)≠0) bn (Or.inl dn))
  rw [map_one] at se
  have sq:=double q e l
  rw [g.height,g.shift,map_mul k,map_mul k] at sq
  have ws:=(map_ne_zero k).mpr g.wsum
  rw [map_add] at ws
  simp only [Diagram.term,Test.mix,←pos,←root,g.shift,st,op,g.height,map_mul k,map_neg k] at u
  exact ExitEqualClock.raw (p.translate (k (P.pos e))) se ws ((map_ne_zero k).mpr g.len)
    c v w sq (mul_ne_zero (q.live e) (q.live l)) u

end
end Three.ExitLink
