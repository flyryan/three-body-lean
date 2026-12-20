import CircularExchange

/-! Transfer both moment pairings to the normal component. -/
namespace Three.Circular
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma transfer (i : Oval.weight m g W Y=Oval.weight m g R H)
    (j : Oval.weight m g R Y= -Oval.weight m g W H)
    (e : X=a • Y+b • H) (f₀ : P=a • H-b • Y) :
    Oval.weight m g W X=Oval.weight m g R P ∧
    Oval.weight m g R X= -Oval.weight m g W P := by
  rw [e,f₀,right_add,right_add,right_sub,right_sub]
  simp only [right_coeff,i,j]
  constructor <;> ring

variable (r₀ : SpinSlice.Rotation m g Q N o k T)
include r₀

theorem self_test (j₀ : Transport m g Q N o k T X Y)
    (x₁ : Moment.Pair m g Q o X (T ∘ X))
    (y₁ : Moment.Pair m g Q o Y (T ∘ Y)) (u₀ : Y≠0)
    (x₀ : T ∘ (T ∘ X)= -X) (y₀ : T ∘ (T ∘ Y)= -Y)
    (v : SpinSlice.Horizontal m g Q D) :
    pairing m g Q N o k D X X=pairing m g Q N o k D (T ∘ X) (T ∘ X) ∧
    pairing m g Q N o k D (T ∘ X) X= -pairing m g Q N o k D X (T ∘ X) := by
  obtain ⟨a,b,e,f⟩ := Moment.simultaneous y₁ r₀.p u₀ x₁
  exact transfer (second r₀ j₀ v x₀ y₀).symm (first r₀ j₀ v) e f

theorem normal_test (w : Motion m g Q U A F Z) (y : Mixed.Curvature m g Q U N k)
    (l₀ : Sphere.spin m g Q U≠0) (v : SpinSlice.Horizontal m g Q D)
    (e₀ : X=AxesPlane.along o N) :
    pairing m g Q N o k D X X=pairing m g Q N o k D (T ∘ X) (T ∘ X) ∧
    pairing m g Q N o k D (T ∘ X) X= -pairing m g Q N o k D X (T ∘ X) := by
  subst X
  obtain ⟨a,b⟩ := AxisChange.fixed r₀.p r₀.n w r₀.dt r₀.tq
  obtain ⟨i,j⟩ := Moment.harmonic r₀.p r₀.dt r₀.tq (Moment.vert r₀.p.axis N) a
  obtain ⟨e,f⟩ := Moment.harmonic r₀.p r₀.dt r₀.tq (Moment.vert r₀.p.axis U) b
  exact self_test r₀ (fun v => r₀.transport w y v) i e (AxisChange.nonzero r₀.p r₀.n w l₀).2 j f v

end
end Three.Circular
