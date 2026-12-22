import SphereSliceSpan

/-! Frozen-plane equations in the transverse case. -/
namespace Three.SphereSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}


structure Locus (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (k : E)
    (o : V E) (W : Idx → E) (a μ h₁ : E) : Prop where
  n : FullNormal.Normal m g Q N
  axis : UnitAxis Q o
  coeff : Scale (Oval.weight m g Q Q) k a μ
  planar : Sphere.Flat o W
  normal : AxesPlane.within o N=μ • (a • Q+W)
  level : a*Oval.weight m g Q Q+2*Oval.weight m g W Q=h₁
  fixed : ∀ {D}, Delta g D → Sphere.Flat o (D ∘ Q) → D ∘ W=0 ∧ D h₁=0

lemma intercept (n : FullNormal.Normal m g Q N) (p : UnitAxis Q o)
    (l : Scale (Oval.weight m g Q Q) k a μ)
    (e : AxesPlane.within o N=μ • (a • Q+W))
    (d : Delta g D) (j : Sphere.Flat o (D ∘ Q)) (w : D ∘ W=0) :
    D (a*Oval.weight m g Q Q+2*Oval.weight m g W Q)=0 := by
  have h := n.orthogonal (show Dilation.Moves g Q (D ∘ Q) from ⟨D,d,rfl⟩)
  rw [←within_pair m g p.axis j N,e,Oval.coeff,Oval.lin,Oval.coeff] at h
  have h' := (mul_eq_zero.mp h).resolve_left l.live
  have t : D 2=0 := by rw [←one_add_one_eq_two,d.law.add,d.law.one,add_zero]
  rw [d.law.add,prodD d.law,prodD d.law,metric_rate m d,component d w,
    Oval.sym m g (D ∘ Q) Q,t,l.constants d]
  linear_combination 2*h'

theorem physical (v : Motion m g Q U A F Z) (s₀ : Sphere.spin m g Q U≠0)
    (n : FullNormal.Normal m g Q N) (p : UnitAxis Q o) (y : Mixed.Curvature m g Q U N k) :
    ∃ W a μ h₁, Locus m g Q N k o W a μ h₁ := by
  obtain ⟨t,P,B,I,x,s,f⟩ := Slice.choice n p
  obtain ⟨_,u,x₀,L,M,T,ax⟩ := RotationGap.branch v s₀ f y
  obtain ⟨a,μ,l⟩ := choose_scale (Slice.pos f).ne' k
  let W := μ⁻¹ • AxesPlane.within o N-a • Q
  have j : Sphere.Flat o W := by
    unfold W
    rw [sub_eq_add_neg,←neg_smul]
    exact flat_add (flat_scale (within_flat _ _) _) (flat_scale p.plane _)
  have e : AxesPlane.within o N=μ • (a • Q+W) := by
    unfold W
    rw [add_sub_cancel,smul_inv_smul₀ l.live]
  obtain ⟨c₁,c₂⟩ := l.members (bI f) y.basic
  have b : Basic g Q W :=
    basic_sub (basic_times (basic_within n.basic (p.basic g)) ((base g Q).inv_mem c₂))
      (basic_times (Basic.self _ _) c₁)
  have l' : Scale (Oval.weight m g Q Q) k a μ := by rw [f.size];exact l
  refine ⟨W,a,μ,_,n,p,l',j,e,rfl,?_⟩
  intro D d pl
  have z := fixed f ax u d pl b (l.constant ax.dx (first f ax) e)
    (l.constant ax.dy (second f ax x₀) e) (l.constant ax.dt (third f ax) e)
  exact ⟨z,intercept n p l' e d pl z⟩

end
end Three.SphereSlice
