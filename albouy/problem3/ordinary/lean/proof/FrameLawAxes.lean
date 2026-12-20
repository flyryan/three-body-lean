import FrameLawBasic

/-! A moving frame with three infinitesimal directions. -/
namespace Three.FrameLaw
noncomputable section
open Umbilic
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g : ℝ →+* K} {x C s c z r a b w : K} {X Y T D : K → K}
  {Q t P B : Idx → K}


structure Axes (g : ℝ →+* K) (Q t P B : Idx → K) (x C s c z r : K) (X Y T : K → K) : Prop where
  dx : Delta g X
  dy : Delta g Y
  dt : Delta g T
  bx : x∈base g Q
  bC : C∈base g Q
  bs : s∈base g Q
  bc : c∈base g Q
  bz : z∈base g Q
  br : r∈base g Q
  bp : Basic g Q P
  free : ∀ a b : K, (∀ i, a*P i+b*B i=0) → a=0 ∧ b=0
  xx : X x=2*C*x*(x+1)
  yx : Y x= -2*s*x
  tx : T x=2*z*x
  xs : X s=x*z
  ys : Y s=x*c
  ts : T s=r
  xq : ∀ i, X (Q i)=P i+x*Q i
  yq : ∀ i, Y (Q i)=B i
  tq : ∀ i, T (Q i)=t i+s*Q i
  xt : ∀ i, X (t i)= -B i+x*t i
  yt : ∀ i, Y (t i)=P i
  tt : ∀ i, T (t i)= -Q i+s*t i
  xp : ∀ i, X (P i)= -x*Q i+(C*(x+1)+x)*P i+s*B i
  yp : ∀ i, Y (P i)= -x*t i-s*P i+C*B i
  tp : ∀ i, T (P i)=(z+s)*P i+(c-1)*B i
  xb : ∀ i, X (B i)=x*t i-s*P i+(C*(x+1)+x)*B i
  yb : ∀ i, Y (B i)= -x*Q i-C*P i-s*B i
  tb : ∀ i, T (B i)=(1-c)*P i+(z+s)*B i

variable (u : Axes g Q t P B x C s c z r X Y T)
include u

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma xy (k : w∈base g Q) : bracket X Y w=2*x*T w+C*x*Y w := by
  refine lift (u.dx.br u.dy) u.dt u.dy (Q:=Q) ?_ k
  intro i
  rw [bracket,u.yq,u.xq,u.dy.law.add,prodD u.dy.law,u.xb,u.yp,u.yx,u.yq,u.tq]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma tx (k : w∈base g Q) : bracket T X w=z*X w+c*Y w := by
  refine lift (u.dt.br u.dx) u.dx u.dy (Q:=Q) ?_ k
  intro i
  rw [bracket,u.xq,u.tq,u.dx.law.add,u.dt.law.add,prodD u.dx.law,prodD u.dt.law,
    u.tp,u.tx,u.tq,u.xt,u.xs,u.xq,u.yq]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma ty (k : w∈base g Q) : bracket T Y w=z*Y w-c*X w := by
  rw [sub_eq_add_neg,←neg_mul]
  refine lift (u.dt.br u.dy) u.dy u.dx (Q:=Q) ?_ k
  intro i
  rw [bracket,u.yq,u.tq,u.dy.law.add,prodD u.dy.law,u.tb,u.yt,u.ys,u.yq,u.xq]
  ring

end
end Three.FrameLaw
