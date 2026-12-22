import ShapeRightFinal

/-! A linear measurement of the three squared distances. -/
namespace Three.ShapeRank
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime ShapeChoice
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ} {w : Edge → ℝ}


/-- Coefficients and side labels are fixed while the snapshot varies. -/
def law (w : Edge → ℝ) (r : Snapshot) :=
  w .x*RealPhase.dist r.1.pair .x ^ 2 + w .y*RealPhase.dist r.1.pair .y ^ 2 +
  w .z*RealPhase.dist r.1.pair .z ^ 2 = 0

/-- The identity just equates the two sides meeting opposite t. -/
def difference (w : Edge → ℝ) (t : Edge) :=
  w t = 0 ∧ w (Axial.left t) + w (Axial.right t) = 0

lemma read (t : Edge) (g : law w r) :
    w (Axial.left t)*RealPhase.dist r.1.pair (Axial.left t)^2 +
    w (Axial.right t)*RealPhase.dist r.1.pair (Axial.right t)^2 +
    w t*RealPhase.dist r.1.pair t^2 = 0 := by
  unfold law at g
  cases t <;> simp only [Axial.left,Axial.right] <;> linear_combination g

lemma index (t i : Edge) : i=t ∨ i=Axial.left t ∨ i=Axial.right t := by
  cases t <;> cases i <;> decide

lemma spread (g : law w r) (e : similar r z) : law w z := by
  obtain ⟨a,_,d⟩:=e
  unfold law at g ⊢
  rw [d,d,d]
  linear_combination a^2*g

lemma same (e : difference w t) (g : IsoCartesian.equalAt t r) : law w r := by
  unfold IsoCartesian.equalAt at g
  have z:=e.1
  have q:=e.2
  cases t <;> simp only [Axial.left,Axial.right] at g q <;>
    unfold law <;> rw [g,z] <;>
    first | linear_combination RealPhase.dist r.1.pair .z ^ 2*q
          | linear_combination RealPhase.dist r.1.pair .y ^ 2*q

end
end Three.ShapeRank
