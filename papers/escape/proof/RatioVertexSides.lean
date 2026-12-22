import RatioVertexForces

/-! Measured roots and their orientation at all vertices. -/
namespace Three.RatioVertex
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RatioNewton
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ}


lemma third (t : Edge) (q : Idx → A) :
    other t q-arm t q=if t=.z then -B t q else B t q := by
  funext i
  cases t <;> simp [other,arm,Axial.left,Axial.right,B,sides]
  ring

lemma squares (t : Edge) (φ : Phase →+* E) :
    let x := φ ∘ arm t position
    let y := φ ∘ other t position
    x ⋆₃ x=φ (rootVar (Axial.left t))^2 ∧
    y ⋆₃ y=φ (rootVar (Axial.right t))^2 ∧
    (y-x) ⋆₃ (y-x)=φ (rootVar t)^2 := by
  dsimp only
  rw [arm_scale,other_scale,third]
  have d (i : Edge) : B i (φ ∘ position) ⋆₃ B i (φ ∘ position)=φ (rootVar i)^2 := by
    rw [sq,Place.base2]
  have neg (x : V E) : (-x) ⋆₃ (-x)=x ⋆₃ x:=by simp [dot3]
  refine ⟨d _,?_,?_⟩
  · rw [other]
    split
    · rw [neg];exact d _
    exact d _
  · split
    · rw [neg];exact d _
    exact d _

lemma moves (w : ∀ f,D (φ f)=φ (m.derivative f)) (t : Edge) :
    D ∘ (φ ∘ arm t position)=φ ∘ arm t velocity ∧
    D ∘ (φ ∘ other t position)=φ ∘ other t velocity := by
  have j : m.derivative ∘ position=velocity:=funext m.Dq
  have i (x : V Phase) : D ∘ (φ ∘ x)=φ ∘ (m.derivative ∘ x) := funext fun _=>w _
  have a (side) : m.derivative ∘ B side position=B side velocity:=
    (Axial.diff m.law side false position).trans (congrArg (B side) j)
  rw [i,i,arm,arm,a,other,other]
  split
  · have x : m.derivative ∘ (-B (Axial.right t) position)= -B (Axial.right t) velocity := by
      rw [←a]
      funext n
      exact m.law.neg _
    rw [x]
    exact ⟨rfl,rfl⟩
  rw [a]
  exact ⟨rfl,rfl⟩

end
end Three.RatioVertex
