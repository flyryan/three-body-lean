import CircularSelf

/-! The two departures from equal orthogonal lengths transform by a common factor. -/
namespace Three.Circular
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


def gap (m : Data) (g : ℝ →+* E) (X Y : Idx → E) :=
  Oval.weight m g X X-Oval.weight m g Y Y

structure Rates (m : Data) (g : ℝ →+* E) (Q : Idx → E) (T : E → E) (f g₁ : E) : Prop where
  one : T f=4*g₁
  two : T g₁= -f
  scale : ∀ {D}, SpinSlice.Horizontal m g Q D → ∃ a, D f=a*f ∧ D g₁=a*g₁

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma harmonic_rates (m : Data) (v : Delta g T) (e : T ∘ X=Y) (i : T ∘ Y= -X) :
    T (gap m g X Y)=4*Oval.weight m g X Y ∧
    T (Oval.weight m g X Y)= -gap m g X Y := by
  rw [gap,v.law.sub,Isotropy.mass_size m v,Isotropy.mass_size m v,
    metric_rate m v,e,i,neg_right,neg_right,Oval.sym m g Y X]
  constructor <;> ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma scale_rates (v : SpinSlice.Horizontal m g Q D)
    (a₀ : pairing m g Q N o k D X X=pairing m g Q N o k D Y Y)
    (b₀ : pairing m g Q N o k D Y X= -pairing m g Q N o k D X Y) :
    ∃ a, D (gap m g X Y)=a*gap m g X Y ∧
      D (Oval.weight m g X Y)=a*Oval.weight m g X Y := by
  refine ⟨2*SpinSlice.component m g Q N o k D Q,?_,?_⟩
  · rw [pairing,pairing,adjusted,adjusted,minus,minus,Oval.coeff,Oval.coeff] at a₀
    rw [gap,v.delta.law.sub,metric_rate m v.delta,metric_rate m v.delta,
      Oval.sym m g X (D ∘ X),Oval.sym m g Y (D ∘ Y)]
    linear_combination 2*a₀
  rw [pairing,pairing,adjusted,adjusted,minus,minus,Oval.coeff,Oval.coeff,
    Oval.sym m g Y X,Oval.sym m g (D ∘ Y) X] at b₀
  rw [metric_rate m v.delta]
  linear_combination b₀

end
end Three.Circular
