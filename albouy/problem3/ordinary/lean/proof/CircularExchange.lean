import SpinSliceFinal

/-! Two differentiations remove the mixed term without averaging. -/
namespace Three.Circular
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


def pairing (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E) (k : E)
    (D : E → E) (X Y : Idx → E) := Oval.weight m g (adjusted m g Q N o k D X) Y

def Transport (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E)
    (k : E) (T : E → E) (X Y : Idx → E) :=
  ∀ {D}, SpinSlice.Horizontal m g Q D →
    T (pairing m g Q N o k D X Y)=pairing m g Q N o k (bracket T D) X Y

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma neg_pair (m : Data) (Q N : Idx → E) (o : V E) (k : E)
    (v : SpinSlice.Horizontal m g Q D) (X Y : Idx → E) :
    pairing m g Q N o k D (-X) Y= -pairing m g Q N o k D X Y := by
  rw [pairing,pairing,adjusted,adjusted,negV v.delta.law,smul_neg,minus,neg_left,neg_left,minus]
  ring

variable (r₀ : SpinSlice.Rotation m g Q N o k T)
include r₀

lemma rate (v : SpinSlice.Horizontal m g Q D) (X Y : Idx → E) :
    T (pairing m g Q N o k D X Y)=pairing m g Q N o k D (T ∘ X) Y+
      pairing m g Q N o k (bracket T D) X Y+pairing m g Q N o k D X (T ∘ Y) := by
  unfold pairing
  rw [metric_rate m r₀.dt,r₀.equivariance v,Oval.lin]

variable (j₀ : Transport m g Q N o k T X Y)
include j₀

lemma first (v : SpinSlice.Horizontal m g Q D) :
    pairing m g Q N o k D (T ∘ X) Y= -pairing m g Q N o k D X (T ∘ Y) := by
  have a := rate r₀ v X Y
  rw [j₀ v] at a
  linear_combination -a

theorem second (v : SpinSlice.Horizontal m g Q D) (x₀ : T ∘ (T ∘ X)= -X)
    (y₀ : T ∘ (T ∘ Y)= -Y) :
    pairing m g Q N o k D (T ∘ X) (T ∘ Y)=pairing m g Q N o k D X Y := by
  have a := congrArg T (first r₀ j₀ v)
  have b : pairing m g Q N o k D X (-Y)= -pairing m g Q N o k D X Y := by
    rw [pairing,pairing,neg_right]
  rw [rate r₀ v,r₀.dt.law.neg,rate r₀ v,x₀,y₀,b,neg_pair _ _ _ _ _ v,first r₀ j₀ (r₀.spin v)] at a
  apply mul_left_cancel₀ (show (2:E)≠0 by norm_num)
  linear_combination a

end
end Three.Circular
