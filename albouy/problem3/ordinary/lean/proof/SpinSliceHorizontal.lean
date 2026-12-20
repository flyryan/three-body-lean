import SpinSliceChoice

/-! The bracket of a horizontal derivative with the tangent rotation stays horizontal. -/
namespace Three.SpinSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {N₀ α u : Idx → E} {τ ρ : E → E → E}


structure Horizontal (m : Data) (g : ℝ →+* E) (Q : Idx → E) (D : E → E) : Prop where
  delta : Delta g D
  spin : Sphere.spin m g Q (D ∘ Q)=0

variable (r₀ : Rotation m g Q N o k T)

lemma Horizontal.planar (v : Horizontal m g Q D) (p : UnitAxis Q o) :
    Sphere.Flat o (D ∘ Q) := p.horizontal v.spin

lemma Horizontal.axis (v : Horizontal m g Q D) (p : UnitAxis Q o) : D ∘ o=0 :=
  p.stationary v.delta (v.planar p)

include r₀

lemma Rotation.axis : T ∘ o=0 :=
  r₀.p.stationary r₀.dt (by rw [r₀.tq];exact planar _ _)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Rotation.qt : Oval.weight m g N (rotor o Q)=0 :=
  n_orth r₀.n r₀.dt r₀.tq

omit r₀ [LinearOrder E] [IsStrictOrderedRing E] in
lemma parallel (i : T ∘ X=rotor o X) (d₀ : Delta g D) (e₀ : D ∘ o=0) :
    T ∘ (D ∘ X)=rotor o (D ∘ X)+bracket T D ∘ X := by
  rw [vec,i,turn_rate d₀ e₀]
  abel

lemma Rotation.spin (v : Horizontal m g Q D) : Horizontal m g Q (bracket T D) := by
  have d₀ := r₀.dt.br v.delta
  have b := v.axis r₀.p
  have z : bracket T D ∘ o=0 := by
    change T ∘ (D ∘ o)-D ∘ (T ∘ o)=0
    rw [b,r₀.axis,dif_zero r₀.dt.law,dif_zero v.delta.law,sub_zero]
  have u : Oval.weight m g (rotor o Q) (D ∘ Q)=0 := by rw [rotation_work,v.spin,dot_zero]
  have e := congrArg T u
  rw [metric_rate m r₀.dt,turn_rate r₀.dt r₀.axis,r₀.tq,
    parallel r₀.tq v.delta b,right_add,turn_skew m g o (rotor o Q),
    r₀.dt.law.zero] at e
  refine ⟨d₀,?_⟩
  rw [spin_planar m g r₀.p.axis r₀.p.plane ((r₀.p.iff_flat d₀).mp z)]
  have a : Oval.weight m g (rotor o Q) (bracket T D ∘ Q)=0 := by linear_combination e
  rw [a,zero_smul]

end
end Three.SpinSlice
