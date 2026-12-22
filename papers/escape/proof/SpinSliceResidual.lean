import SpinSliceHorizontal

/-! The in-plane part of the departure from scalar curvature. -/
namespace Three.SpinSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {N₀ α u : Idx → E} {τ ρ : E → E → E}


def residual (Q N : Idx → E) (o : V E) (k : E) (D : E → E) : Idx → E :=
  D ∘ AxesPlane.within o N-k • (D ∘ Q)

def component (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E) (k : E)
    (D : E → E) (W : Idx → E) :=
  Oval.weight m g (residual Q N o k D) W/Oval.weight m g Q Q

variable (r₀ : Rotation m g Q N o k T)
include r₀

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Rotation.size :
    T (Oval.weight m g Q Q)=0 := by
  rw [metric_rate m r₀.dt,r₀.tq,Oval.sym m g (rotor o Q) Q,Torque.perpendicular,add_zero]

lemma Rotation.residual_change (v : Horizontal m g Q D) :
    T ∘ residual Q N o k D=
      rotor o (residual Q N o k D)+residual Q N o k (bracket T D) := by
  have b := v.axis r₀.p
  rw [residual,subV r₀.dt.law,coeffV r₀.dt.law,r₀.tk,zero_smul,zero_add,
    parallel r₀.tn v.delta b,parallel r₀.tq v.delta b,smul_add,AxesPlane.turn_sub,
    AxesPlane.turn_scale,residual]
  abel

lemma Rotation.coordinate (v : Horizontal m g Q D) (i : T ∘ W=rotor o W) :
    T (component m g Q N o k D W)=component m g Q N o k (bracket T D) W := by
  rw [component,component,div_eq_mul_inv,div_eq_mul_inv,prodD r₀.dt.law,
    killInv r₀.dt.law r₀.size,mul_zero,add_zero,metric_rate m r₀.dt,r₀.residual_change v,
    i,Oval.lin,turn_skew m g o (residual Q N o k D)]
  ring

lemma Rotation.residual_flat (v : Horizontal m g Q D) :
    Sphere.Flat o (residual Q N o k D) :=
  (flat_change v.delta (v.axis r₀.p) (within_flat o N)).diff (flat_scale (v.planar r₀.p) k)

lemma Rotation.residual_orth (y : Mixed.Curvature m g Q U N k)
    (v : Horizontal m g Q D) (i : allowed m g Q W) :
    Oval.weight m g (residual Q N o k D) W=0 := by
  rw [residual,minus,within_rate v.delta (v.axis r₀.p),
    within_pair m g r₀.p.axis (r₀.p.horizontal i.2),Oval.coeff,
    y.horizontal v.delta v.spin W i,sub_self]

end
end Three.SpinSlice
