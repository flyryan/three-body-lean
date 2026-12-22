import SpinAxisRead

/-! The two accelerations have different coefficients by velocity freedom. -/
namespace Three.SpinAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


lemma distinct (l : Motion m g Q U A F Z)
    (b : axis t false A=c • axis t false Q) (j : axis t true A=d • axis t true Q) :
    c≠d := by
  intro e
  apply l.not_central c
  apply sub_eq_zero.mp
  apply Axial.determines t
  intro i
  rw [Axial.sub,Axial.scale]
  cases i
  · rw [b,sub_self]
  rw [j,e,sub_self]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma derivative (d₀ : Law F) (q : F ∘ Q=U) (t : Edge) (i : Bool) :
    F ∘ axis t i Q=axis t i U := by
  rw [Axial.commutes F d₀.add d₀.sub,q]

variable (w : Ruler.At m h ℓ S φ)
include w

lemma accelerations (n : ∃ r∈S, area r≠0) (p : Match m t S) (i : Bool) :
    ∃ c : E, axis t i (φ ∘ (m.derivative ∘ velocity))=c • axis t i (φ ∘ position) :=
  Symmetry.Gram.Coordinates.proportional (central w p i) (Umbilic.pos (nondegenerate w n t i)).ne'

theorem generic (n : ∃ r∈S, area r≠0) (p : Match m t S)
    (l : Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z) :
    Orth (axis t false (φ ∘ position)) (axis t false (φ ∘ velocity))
      (axis t true (φ ∘ position)) (axis t true (φ ∘ velocity)) := by
  obtain ⟨c,j⟩ := accelerations w n p false
  obtain ⟨d,k⟩ := accelerations w n p true
  have b := derivative l.flow.law l.u t false
  have a := derivative l.flow.law l.u t true
  rw [j] at b
  rw [k] at a
  exact orthogonal l.flow.law (derivative l.flow.law l.q t false)
    (derivative l.flow.law l.q t true) b a (distinct l j k) (axes_perp w p)

end
end Three.SpinAxis
