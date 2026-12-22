import ShapeWeightsFinal

/-! Reorder the Newtonian edges so that the chosen denominator can be any side. -/
namespace Three.ShapeSingle
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime 
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


/-- Any of the three edges may be singled out, with the other two weighted positively. -/
def relation (t : Edge) (b f : ℝ) (r : Snapshot) :=
  RealPhase.dist r.1.pair (Axial.left t)^2+b*RealPhase.dist r.1.pair (Axial.right t)^2=
  f*RealPhase.dist r.1.pair t^2

lemma lift (w : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (l : ∀ r∈S,relation t b f r) :
    φ (rootVar (Axial.left t))^2+φ (sc b)*φ (rootVar (Axial.right t))^2=
    φ (sc f)*φ (rootVar t)^2 := by
  rw [←sub_eq_zero,←map_pow,←map_pow,←map_pow,←map_mul,←map_mul,←map_add,
    ←map_sub,←RingHom.mem_ker,k]
  rintro _ ⟨p,i,rfl⟩
  simp only [map_sub,map_add,map_mul,map_pow,read_scalar (w p i),
    Jacobi.root_value (w p i),sub_eq_zero]
  exact l p i

lemma rates [CharZero E] [LinearOrder E] [IsStrictOrderedRing E] (d₀ : Law D)
    (y : ∀ x,D (φ x)=φ (m.derivative x)) (lengths : ∀ j:Edge,0<φ (rootVar j))
    (b₀ : 0<b) (f₀ : 0<f)
    (e : φ (rootVar (Axial.left t))^2+φ (sc b)*φ (rootVar (Axial.right t))^2=
      φ (sc f)*φ (rootVar t)^2) :
    D (φ (rootVar (Axial.left t))/φ (rootVar t))=0 ∧
    D (φ (rootVar (Axial.right t))/φ (rootVar t))=0 := by
  have n:=RightEdges.swap (ShapeOrder.reverse (realize d₀ y t) (lengths _).ne') (lengths _).ne'
  by_cases h:f≠1 ∨ b≠1
  · exact ShapeOrder.weighted_orders n (RatioVertex.positive _ _ _) (RatioVertex.positive _ _ _)
      (RatioVertex.positive _ _ _) (lengths _) (lengths _) (lengths _) (φ.comp sc) (RatioVertex.fixed y) b₀ f₀ h e
  push Not at h
  obtain ⟨rfl,rfl⟩:=h
  simp only [map_one,one_mul] at e
  exact RightEdges.ratios n (RatioVertex.positive _ _ _) (RatioVertex.positive _ _ _)
    (RatioVertex.positive _ _ _) (lengths _).ne' e

end
end Three.ShapeSingle
