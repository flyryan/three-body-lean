import OrbitDenseFinal

/-! The three directions change the curvature and the planar normal in step. -/
namespace Three.SphereSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}


structure Rate (Q R : Idx → E) (I k u : E) (D : E → E) : Prop where
  size : D I=2*u*I
  change : D k=(2-k)*u*k
  projected : ∀ i, D (R i)=k*D (Q i)+(2-k)*u*R i

variable (f : Slice.Shape m g Q N o t P B I x s)
    (ax : FrameLaw.Axes g Q t P B x (1-k) s 1 ((1-k)*s) ((1-k)*(1+s^2)) L M T)
include f ax

lemma first :
    Rate Q (AxesPlane.within o N) I k x L := by
  refine ⟨?_,?_,?_⟩
  · have e : L ∘ Q=P+x • Q := funext ax.xq
    rw [size_rate f ax.dx,e,Oval.lin,Oval.coeff,f.pq,f.size]
    ring
  · have e := (FrameLaw.slopes ax).2
    rw [ax.dx.law.sub,ax.dx.law.one] at e
    linear_combination -e
  intro i
  rw [f.form]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ax.dx.law.sub,prodD ax.dx.law,
    ax.xs,ax.xq,ax.xt,ax.xp]
  ring

lemma second (xp : 0<x) :
    Rate Q (AxesPlane.within o N) I k 0 M := by
  refine ⟨?_,?_,?_⟩
  · have e : M ∘ Q=B := funext ax.yq
    rw [size_rate f ax.dy,e,bq f]
    ring
  · have e := (FrameLaw.slopes ax).1
    rw [sub_self,mul_zero,ax.dy.law.sub,ax.dy.law.one] at e
    have r := (mul_eq_zero.mp e).resolve_left (by linarith)
    linear_combination -r
  intro i
  rw [f.form]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ax.dy.law.sub,prodD ax.dy.law,
    ax.ys,ax.yq,ax.yt,ax.yp]
  ring

lemma third :
    Rate Q (AxesPlane.within o N) I k s T := by
  refine ⟨?_,?_,?_⟩
  · have e : T ∘ Q=t+s • Q := funext ax.tq
    rw [size_rate f ax.dt,e,Oval.lin,Oval.coeff,Oval.sym m g t Q,qt f,f.size]
    ring
  · have e := (FrameLaw.right_pair ax).2
    rw [ax.dy.law.one,ax.dt.law.sub,ax.dt.law.one] at e
    linear_combination e
  intro i
  rw [f.form]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ax.dt.law.sub,prodD ax.dt.law,
    ax.ts,ax.tq,ax.tt,ax.tp]
  ring

end
end Three.SphereSlice
