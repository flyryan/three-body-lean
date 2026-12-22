import CircularFinal

/-! The angular momentum of a horizontal commutator. -/
namespace Three.RotationGap
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma torque (v : SpinSlice.Horizontal m g Q D) (w : SpinSlice.Horizontal m g Q J)
    (e : Sphere.spin m g (D ∘ Q) (J ∘ Q)=a • o) :
    Sphere.spin m g Q (bracket D J ∘ Q)=(-2*a) • o := by
  have l := congrArg (fun W => D ∘ W) w.spin
  have r := congrArg (fun W => J ∘ W) v.spin
  rw [spin_rate m v.delta,e,dif_zero v.delta.law,add_comm,←eq_neg_iff_add_eq_zero] at l
  rw [spin_rate m w.delta,spin_flip m g (J ∘ Q),e,dif_zero w.delta.law,add_comm,
    ←eq_neg_iff_add_eq_zero,neg_neg] at r
  rw [vec,spinSub,l,r]
  funext i
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma correction (r₀ : SpinSlice.Rotation m g Q N o k T) (v : SpinSlice.Horizontal m g Q D)
    (w : SpinSlice.Horizontal m g Q J)
    (e : Sphere.spin m g (D ∘ Q) (J ∘ Q)=a • o) (a₀ : a≠0) :
    ∃ b : E, b≠0 ∧ SpinSlice.Horizontal m g Q (fun x => bracket D J x-b*T x) := by
  refine ⟨(-2*a)/Oval.weight m g Q Q,
    div_ne_zero (mul_ne_zero (by norm_num) a₀) r₀.n.size.ne',
    (v.delta.br w.delta).sub (r₀.dt.scale _),?_⟩
  change Sphere.spin m g Q (bracket D J ∘ Q-((-2*a)/Oval.weight m g Q Q) • (T ∘ Q))=0
  rw [spinSub,torque v w e,spinScale,r₀.tq,spin_rotor m g r₀.p.plane,
    smul_smul,div_mul_cancel₀ _ r₀.n.size.ne',sub_self]

end
end Three.RotationGap
