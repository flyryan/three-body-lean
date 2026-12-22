import RatioVertexSides

/-! The chosen physical coordinates solve the common-vertex equations over every differential specialization. -/
namespace Three.RatioVertex
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RatioNewton
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ}


abbrev parameter (φ : Phase →+* E) (m : Data) (t : Edge) := φ (sc (gm m t))

lemma fixed (w : ∀ f,D (φ f)=φ (m.derivative f)) (a : ℝ) : D (φ (sc a))=0 := by
  rw [w,show m.derivative (sc a)=0 from m.Dconst a,map_zero]

theorem realize (g : Law D) (w : ∀ f,D (φ f)=φ (m.derivative f)) (t : Edge) :
    Edges D (parameter φ m t) (parameter φ m (Axial.right t)) (parameter φ m (Axial.left t))
      (φ (rootVar (Axial.left t))) (φ (rootVar (Axial.right t))) (φ (rootVar t))
      (φ ∘ arm t position) (φ ∘ other t position) (φ ∘ arm t velocity) (φ ∘ other t velocity) := by
  obtain ⟨u,v⟩:=moves w t
  obtain ⟨a,b,c⟩:=squares t φ
  have d (x : V Phase) : D ∘ (φ ∘ x)=φ ∘ (m.derivative ∘ x):=funext fun _ =>w _
  have l : m.derivative ∘ arm t velocity=arm t (m.derivative ∘ velocity):=
    Axial.diff m.law (Axial.left t) false _
  have r : m.derivative ∘ other t velocity=other t (m.derivative ∘ velocity):=by
    have i : m.derivative ∘ B (Axial.right t) velocity=B (Axial.right t) (m.derivative ∘ velocity):=
      Axial.diff m.law (Axial.right t) false _
    rw [other,other]
    split
    · rw [←i]
      funext n
      exact m.law.neg _
    exact i
  refine ⟨g,⟨fixed w _,fixed w _,fixed w _⟩,Place.radius _ _,Place.radius _ _,a,b,c,u,v,?_,?_⟩
  · rw [d,l,(force m t).1,read_force]
  · rw [d,r,(force m t).2,read_force]

lemma positive [LinearOrder E] [IsStrictOrderedRing E] (φ : Phase →+* E) (m : Data) (t : Edge) :
    0<parameter φ m t := Jacobi.positive (φ.comp sc) (entry m t)

end
end Three.RatioVertex
