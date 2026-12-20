import SphereSliceRate

/-! Use one normalization for a hyperplane or a sphere. -/
namespace Three.SphereSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}


structure Scale (I k a μ : E) : Prop where
  live : μ≠0
  ratio : k=μ*a
  cases : (a=0 ∧ μ=I) ∨ (a=1 ∧ μ=k)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma choose_scale (h : I≠0) (k : E) : ∃ a μ, Scale I k a μ := by
  by_cases z : k=0
  · exact ⟨0,I,h,by rw [mul_zero,z],Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨1,k,z,by rw [mul_one],Or.inr ⟨rfl,rfl⟩⟩

variable (l : Scale I k a μ)
include l

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Scale.constants (d : Delta g D) : D a=0 := by
  rcases l.cases with h|h
  · rw [h.1,d.law.zero]
  rw [h.1,d.law.one]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Scale.members (e : I∈base g Q) (z : k∈base g Q) :
    a∈base g Q ∧ μ∈base g Q := by
  refine ⟨fun _ d _ => l.constants d,?_⟩
  rcases l.cases with h|h
  · exact h.2.symm ▸ e
  exact h.2.symm ▸ z

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Scale.deriv (h : Rate Q R I k x D) : D μ=(2-k)*x*μ := by
  rcases l.cases with j|j
  · have t := l.ratio
    rw [j.1,mul_zero] at t
    rw [j.2,h.size,t]
    ring
  rw [j.2,h.change]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Scale.constant (d : Delta g D) (h : Rate Q R I k x D)
    (e : R=μ • (a • Q+W)) : D ∘ W=0 := by
  funext i
  change D (W i)=0
  have y := h.projected i
  rw [e] at y
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,prodD d.law,d.law.add,
    l.deriv h,l.constants d] at y
  apply (mul_eq_zero.mp (show μ*D (W i)=0 from ?_)).resolve_left l.live
  rw [l.ratio] at y
  linear_combination y

end
end Three.SphereSlice
