import CircularScalars

/-! A nonzero component of a horizontal bracket forces circularity. -/
namespace Three.Circular
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Rates.br (j₀ : Rates m g Q T f g₁) (v : SpinSlice.Horizontal m g Q D)
    (w : SpinSlice.Horizontal m g Q J) :
    ∃ a, bracket D J f=a*f ∧ bracket D J g₁=a*g₁ := by
  obtain ⟨a,e,i⟩ := j₀.scale v
  obtain ⟨b,h,r⟩ := j₀.scale w
  refine ⟨D b-J a,?_,?_⟩
  · rw [bracket,e,h,prodD v.delta.law,prodD w.delta.law,e,h]
    ring
  rw [bracket,i,r,prodD v.delta.law,prodD w.delta.law,i,r]
  ring

theorem Rates.vanish (j₀ : Rates m g Q T f g₁)
    (v : SpinSlice.Horizontal m g Q D) (w : SpinSlice.Horizontal m g Q J) (b₀ : b≠0)
    (h : SpinSlice.Horizontal m g Q (fun x => bracket D J x-b*T x)) : f=0 ∧ g₁=0 := by
  obtain ⟨a,p,e⟩ := j₀.br v w
  obtain ⟨c,j,i⟩ := j₀.scale h
  change bracket D J f-b*T f=c*f at j
  change bracket D J g₁-b*T g₁=c*g₁ at i
  rw [p,j₀.one] at j
  rw [e,j₀.two] at i
  have z : f^2+4*g₁^2=0 := by
    apply mul_left_cancel₀ b₀
    linear_combination f*i-g₁*j
  constructor
  · apply eq_zero_of_pow_eq_zero (n:=2)
    nlinarith [sq_nonneg g₁,sq_nonneg f]
  apply eq_zero_of_pow_eq_zero (n:=2)
  nlinarith [sq_nonneg g₁,sq_nonneg f]

theorem rates (r₀ : SpinSlice.Rotation m g Q N o k T) (w : Motion m g Q U A F Z)
    (y : Mixed.Curvature m g Q U N k) (l₀ : Sphere.spin m g Q U≠0)
    (e : X=AxesPlane.along o N) :
    Rates m g Q T (gap m g X (T ∘ X)) (Oval.weight m g X (T ∘ X)) := by
  have q : T ∘ (T ∘ X)= -X := by
    rw [e]
    exact (Moment.harmonic r₀.p r₀.dt r₀.tq (Moment.vert r₀.p.axis N)
      (AxisChange.fixed r₀.p r₀.n w r₀.dt r₀.tq).1).2
  obtain ⟨a,b⟩ := harmonic_rates m r₀.dt rfl q
  refine ⟨a,b,?_⟩
  intro D v
  obtain ⟨i,j⟩ := normal_test r₀ w y l₀ v e
  exact scale_rates v i j

end
end Three.Circular
