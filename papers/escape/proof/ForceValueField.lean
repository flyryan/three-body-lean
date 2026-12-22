import ForceValueProject

/-! Membership and the position polynomial. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


lemma InField.dot (u : InField H₀ n) (v : InField H₀ o) : n ⋆₃ o∈H₀ :=
  H₀.add_mem (H₀.add_mem (H₀.mul_mem (u _) (v _)) (H₀.mul_mem (u _) (v _)))
    (H₀.mul_mem (u _) (v _))

lemma InField.side (q : InField H₀ Q) (i : Edge) : InField H₀ (Axial.B i Q) := by
  cases i
  · exact fun j => q (.inl j)
  · exact fun j => q (.inr j)
  exact fun j => H₀.add_mem (q (.inl j)) (q (.inr j))

lemma InField.metric (g₀ : InField H₀ g) (q : InField H₀ Q) (w : InField H₀ W) (m : Data) :
    Oval.weight m g Q W∈H₀ :=
  H₀.add_mem (H₀.add_mem (H₀.mul_mem (g₀ _) ((q.side .x).dot (w.side .x)))
    (H₀.mul_mem (g₀ _) ((q.side .y).dot (w.side .y))))
      (H₀.mul_mem (g₀ _) ((q.side .z).dot (w.side .z)))

structure Equation (g : ℝ →+* E) (Q : Idx → E) (ψ : RealPhase.Data.Restriction.R →+* E)
    (p : RealPhase.Data.Restriction.R) : Prop where
  param : ∀ a, ψ (MvPolynomial.C a)=g a
  values : ψ ∘ MvPolynomial.X=Q
  tangent : ∀ V, Dilation.Moves g Q V ↔ FullNormal.test ψ V p=0

variable (u : Equation g Q ψ p)
include u

lemma Equation.polys (g₀ : InField H₀ g) (q : InField H₀ Q) : InField H₀ ψ := by
  intro s
  induction s using MvPolynomial.induction_on with
  | C a => rw [u.param];exact g₀ a
  | add s t a b => rw [map_add];exact H₀.add_mem a b
  | mul_X s i a =>
    rw [map_mul,show ψ (MvPolynomial.X i)=Q i from congrFun u.values i]
    exact H₀.mul_mem a (q i)

omit u in
lemma InField.diff (l : InField H₀ ψ) (q : InField H₀ Q) (s : RealPhase.Data.Restriction.R) :
    FullNormal.test ψ Q s∈H₀ :=
  H₀.sum_mem fun _ _ => H₀.mul_mem (q _) (l _)

lemma Equation.rate (d : Delta g D) (s : RealPhase.Data.Restriction.R) :
    D (ψ s)=FullNormal.test ψ (D ∘ Q) s := by
  have v := FullNormal.differentiate (ψ:=ψ) d.law
    (fun t => (congrArg D (u.param t)).trans (d.fixed t)) s
  rw [u.values] at v
  exact v

end
end Three.ForceValue
