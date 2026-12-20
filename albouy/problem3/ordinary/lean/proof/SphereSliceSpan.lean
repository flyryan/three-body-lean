import SphereSliceNormalize

/-! The axes detect every differential with the plane fixed. -/
namespace Three.SphereSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}


variable (f : Slice.Shape m g Q N o t P B I x s)
    (ax : FrameLaw.Axes g Q t P B x (1-k) s 1 ((1-k)*s) ((1-k)*(1+s^2)) L M T)
include f ax

lemma fixed (p : P≠0) (d : Delta g D) (pl : Sphere.Flat o (D ∘ Q))
    (w : Basic g Q W) (l : L ∘ W=0) (r : M ∘ W=0) (j : T ∘ W=0) :
    D ∘ W=0 := by
  let b := Oval.weight m g t (D ∘ Q)/I
  let G := fun z => D z-b*T z
  have de : Delta g G := d.sub (ax.dt.scale b)
  have u : G ∘ Q=D ∘ Q-b • (t+s • Q) := by
    funext i
    change D (Q i)-b*T (Q i)=D (Q i)-b*(t i+s*Q i)
    rw [ax.tq]
  have z : G ∘ o=0 := by
    have i := f.p.stationary d pl
    have k := third_axis f ax.dt (funext ax.tq)
    funext v
    change (D ∘ o) v-b*(T ∘ o) v=0
    rw [i,k,Pi.zero_apply,mul_zero,sub_zero]
  have a : Circle.allowed m g Q (G ∘ Q) := by
    refine ⟨⟨G,de,rfl⟩,?_⟩
    rw [spin_planar m g f.p.axis f.p.plane ((f.p.iff_flat de).mp z),←f.tq,u,
      right_sub,right_coeff,right_add,right_coeff,tt f,Oval.sym m g t Q,qt f,
      mul_zero,add_zero,show b*I=_ from div_mul_cancel₀ _ (pos f).ne',sub_self,zero_smul]
  obtain ⟨α,β,e⟩ := Slice.basis f p a
  have v (i) : G (Q i)=α*L (Q i)+β*M (Q i) := by
    rw [ax.xq,ax.yq]
    exact congrFun e i
  funext i
  have h := FrameLaw.lift de ax.dx ax.dy v (w.at_mem i)
  change D (W i)-b*(T ∘ W) i=α*(L ∘ W) i+β*(M ∘ W) i at h
  rw [l,r,j,Pi.zero_apply,mul_zero,mul_zero,mul_zero,add_zero,sub_zero] at h
  exact h

end
end Three.SphereSlice
