import RateBridgeFinal

/-! Read the angular vector and the moving edges of a fixed-plane family. -/
namespace Three.SpinRead
noncomputable section
open RealPhase RealPhase.Fibre RealPhase.Data ZPlane
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {F : E → E}


structure Record (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot)
    (φ : Phase →+* E) (F : E → E) (A : Axes E) (g : Mix E) : Prop
    extends Ruler.At m h ℓ S φ, g.Fits m (scalar φ), Aligned A (first φ) (second φ) where
  law : Law F
  flow : ∀ p, F (φ p)=φ (m.derivative p)
  speeds : A.n ⋆₃ speed₁ φ=0 ∧ A.n ⋆₃ speed₂ φ=0

namespace Record
variable (r : Record m h ℓ S φ F A g)
include r

omit [CharZero E] in
lemma real (a) : F (scalar φ a)=0 := by
  rw [scalar,RingHom.comp_apply,r.flow,m.dsc,map_zero]

omit [CharZero E] in
lemma at_position (i) : F (φ (position i))=φ (velocity i) := by
  rw [r.flow];exact congrArg φ (m.Dq i)

omit [CharZero E] in
lemma first' : F ∘ first φ=speed₁ φ := funext fun i => r.at_position (.inl i)
omit [CharZero E] in
lemma second' : F ∘ second φ=speed₂ φ := funext fun i => r.at_position (.inr i)

lemma frame : A.Fixed F := by
  apply r.toAligned.fixed r.law
  · rw [r.first'];exact r.speeds.1
  · rw [r.second'];exact r.speeds.2

omit [CharZero E] in
lemma angular : first φ ×₃ (φ ∘ m.P₁)+second φ ×₃ (φ ∘ m.P₂)=scalar φ ∘ ℓ := by
  have e : φ ∘ m.L=scalar φ ∘ ℓ := by
    funext i
    change φ (m.L i)=φ (sc (ℓ i))
    rw [←sub_eq_zero,←map_sub,r.toAt.vanishes]
    exact (joint_le.mp (level_below r.level)).2 i
  rw [Data.L,map_addv,map_cross,map_cross] at e
  exact e
end Record

end
end Three.SpinRead
