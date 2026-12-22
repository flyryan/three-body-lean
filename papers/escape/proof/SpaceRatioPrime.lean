import SpaceAngleFinal

/-! The ordered generic point sees all three actual lengths as positive. -/
namespace Three.SpaceRatio
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot}


theorem prime (b : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (d : m.Invariant (equationsOf S)) (h : 0<a) (n : a≠1)
    (g : ∀ r∈S,shape t a r) : Ruler.Straight S := by
  obtain ⟨U,k,f₀⟩:=Jacobi.generic (W:=relative '' S) q
  let φ:=germAt U
  change RingHom.ker φ=equationsOf S at k
  have w (x) : φ x=0 ↔ x∈equationsOf S := by rw [←RingHom.mem_ker,k]
  have p : Rule φ (φ ∘ m.derivative):=m.law.post φ
  obtain ⟨F,f,l⟩:=(descend p (fun x v=>(w _).mpr (d x ((w _).mp v)))).total
  have u : ∀ x,F (φ x)=φ (m.derivative x):=fun x=>l _ _ ⟨x,rfl,rfl⟩
  have r : 0<φ (sc a):=Jacobi.positive (φ.comp sc) h
  have e : φ (sc a)≠1:= by
    intro h₁
    apply n
    apply (φ.comp sc).injective
    rw [map_one]
    exact h₁
  have lengths (j:Edge):0<φ (rootVar j):=f₀ _ (Jacobi.pos_root b j)
  have v:=SpaceAngle.straight (realize f u t) (RatioVertex.positive _ _ _) (RatioVertex.positive _ _ _)
    (RatioVertex.positive _ _ _) r e (RatioVertex.fixed u a) (RatioTrace.scale b k g)
    (div_pos (lengths _) (lengths _))
  exact RatioTrace.down b k v

theorem common (b : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (d : m.Invariant (equationsOf S)) (ha : 0<a) (n : a≠1)
    (g : ∀ r∈S,shape t a r) : LineShape.SingleShape S :=
  RatioEuler.common b q (prime b q d ha n g) ha n g

end
end Three.SpaceRatio
