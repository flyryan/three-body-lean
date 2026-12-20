import SpinSliceMixed

/-! Commutation of the corrected derivatives in the perpendicular terms. -/
namespace Three.SpinSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {N₀ α u : Idx → E} {τ ρ : E → E → E}


def adjusted (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E)
    (k : E) (D : E → E) (X : Idx → E) :=
  D ∘ X-component m g Q N o k D Q • X

variable (r₀ : Rotation m g Q N o k T)
include r₀

lemma Rotation.equivariance (v : Horizontal m g Q D) (X : Idx → E) :
    T ∘ adjusted m g Q N o k D X=
      adjusted m g Q N o k D (T ∘ X)+adjusted m g Q N o k (bracket T D) X := by
  rw [adjusted,adjusted,adjusted,subV r₀.dt.law,coeffV r₀.dt.law,r₀.coordinate v r₀.tq,vec]
  abel

theorem Rotation.transport (w : Motion m g Q U A F Z) (y : Mixed.Curvature m g Q U N k)
    (v : Horizontal m g Q D) :
    T (Oval.weight m g (adjusted m g Q N o k D (AxesPlane.along o N)) (AxesPlane.along o U))=
    Oval.weight m g (adjusted m g Q N o k (bracket T D) (AxesPlane.along o N))
      (AxesPlane.along o U) := by
  have t : T ∘ rotor o Q=rotor o (rotor o Q) := by rw [turn_rate r₀.dt r₀.axis,r₀.tq]
  rw [adjusted,adjusted,r₀.mixed w y v,r₀.mixed w y (r₀.spin v),prodD r₀.dt.law,
    r₀.dt.law.neg,r₀.coordinate v t,r₀.axial w,mul_zero,add_zero]

end
end Three.SpinSlice
