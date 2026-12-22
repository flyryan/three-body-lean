import ExitIsolatedFinal

/-! Closure equations when the two squares coincide. -/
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


structure Linked (P : Diagram) (l e f : Edge) (b d : ℝ) : Prop where
  doublet : tied P e f
  height : P.h l=P.h e*b
  shift : P.step e l=P.h e*d
  len : P.dot l l≠0
  wsum : P.wt e l+P.wt f l≠0
  dot₁ : P.dot e l=P.dot l l*(-(1+b)/2)
  area₁ : P.area e l=P.dot l l*(-d/2)
  dot₂ : P.dot f l=P.dot l l*(-(1-b)/2)
  area₂ : P.area f l=P.dot l l*(d/2)
  first : P.dot e e=P.dot l l*ExitTwin.I b d
  second : P.dot f f=P.dot l l*ExitTwin.J b d

structure Closed (P : Diagram) (k : ℝ →+* K) (Z : Test K) (l e f : Edge) : Prop where
  e_row : Z.Z e f+Z.Z e l= -2*k (P.dot e e)*Z.x e
  f_row : Z.Z e f+Z.Z f l= -2*k (P.dot f f)*Z.x f
  l_row : Z.Z e l+Z.Z f l= -2*k (P.dot l l)*Z.x l

omit [CharZero K] [IsAlgClosed K] in
theorem together (k : ℝ →+* K) (A B : K)
    (x : Closed P (RingHom.id ℝ) X l e f) (y : Closed P (RingHom.id ℝ) Y l e f) :
    Closed P k (join k X Y A B) l e f := by
  obtain ⟨a,b,c⟩:=x
  obtain ⟨u,v,w⟩:=y
  replace a:=congrArg k a
  replace b:=congrArg k b
  replace c:=congrArg k c
  replace u:=congrArg k u
  replace v:=congrArg k v
  replace w:=congrArg k w
  simp only [RingHom.id_apply,map_mul,map_neg,map_add,map_ofNat] at a b c u v w
  constructor <;> simp only [join]
  · linear_combination A*a+B*u
  · linear_combination A*b+B*v
  · linear_combination A*c+B*w

end
end Three.ExitLink
