import CurvePlane

/-! When the family has height at least six, each included plane contributes a distinct height-six component. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def sizeSix (S : Set Snapshot) (Q : Ideal CartesianRing) :=
  Q∈(cartEquations S).minimalPrimes ∧ Q.height=6

lemma retain (t : 6≤(cartEquations S).height)
    (i : flat m h n ⊆ S) (q : sizeSix (flat m h n) Q) :
    sizeSix S Q := by
  have p := q.1.1.1
  have d : cartEquations S≤Q := le_trans (show cartEquations S≤cartEquations (flat m h n)
    from fun _ f r v => f r (i v)) q.1.1.2
  refine ⟨⟨⟨p,d⟩,?_⟩,q.2⟩
  intro P k u
  by_contra g
  let _ := k.1
  have b := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne u (fun l => g l.ge))
  have l := (add_le_add_left (t.trans (Ideal.height_mono k.2)) 1).trans b
  rw [q.2] at l
  norm_num at l

lemma represents (t : 6≤(cartEquations S).height)
    (g : n≠0) (i : flat m h n ⊆ S) :
    ∃ Q, sizeSix S Q ∧ ∃ r∈cartPiece S Q, area r≠0 ∧ Frame.inPlane n r := by
  have b := flat_level m h n
  have l := flat_persists m h n
  have u : 6≤(cartEquations (flat m h n)).height :=
    t.trans (Ideal.height_mono (fun _ f r v => f r (i v)))
  have f := mt (Shape.mixed b l).mpr (flat_gram m h g)
  have w : ¬∀ Q∈(cartEquations (flat m h n)).minimalPrimes, Q.height=6 →
      ¬onePlane (cartPiece (flat m h n) Q) := fun j => f ⟨u,fun _ => j⟩
  push Not at w
  obtain ⟨Q,q,d,_⟩ := w
  obtain ⟨r,z,v⟩ := six_on_piece b l q d.le
  exact ⟨Q,retain t i ⟨q,d⟩,r,⟨i z.1,z.2⟩,v,z.1.2⟩

end
end Three.Curve
