import RatioNewtonFinal

/-! A consistent orientation of two edges with a common vertex in every labeling. -/
namespace Three.RatioVertex
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RatioNewton
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ}


def arm (t : Edge) (q : Idx → A) := B (Axial.left t) q
def other (t : Edge) (q : Idx → A) : V A :=
  if t=.z then -B (Axial.right t) q else B (Axial.right t) q

def gm (m : Data) (t : Edge) := m.G*Jacobi.opposite m t

def lawAt (k u v r l w : A) (X Y : V A) :=
  (-((k+u)*r^3)) • X+(v*w^3) • (Y-X)-(v*l^3) • Y

lemma arm_scale {R : Type} [CommRing R] (f : A →+* R) (t : Edge) (q : Idx → A) :
    f ∘ arm t q=arm t (f ∘ q) := Axial.hom f (Axial.left t) false q

lemma other_scale {R : Type} [CommRing R] (f : A →+* R) (t : Edge) (q : Idx → A) :
    f ∘ other t q=other t (f ∘ q) := by
  have h : f ∘ B (Axial.right t) q=B (Axial.right t) (f ∘ q) :=
    Axial.hom f _ false _
  rw [other,other]
  split
  · rw [←h]
    funext i
    exact map_neg _ _
  exact h

lemma normal (q : Idx → A) (t : Edge) :
    arm t q ×₃ other t q=if t=.y then B .x q ×₃ B .y q else -(B .x q ×₃ B .y q) := by
  funext i
  cases t <;> fin_cases i <;>
    simp [arm,other,Axial.left,Axial.right,B,sides,cross] <;> ring

end
end Three.RatioVertex
