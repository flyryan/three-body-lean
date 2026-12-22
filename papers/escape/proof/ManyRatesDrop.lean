import ManyRatesOpen

/-! A finite cover can be reduced one component at a time. -/
namespace Three.ManyRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S T : Set Snapshot} {r : Snapshot}
  {q v : Triple} {P : Ideal CartesianRing} {f : CartesianRing} {g a : R}
  {W : Finset (Ideal CartesianRing)}


def outside (f : CartesianRing) (S : Set Snapshot) (W : Finset (Ideal CartesianRing))
    (q : Triple) : Set Triple :=
  {v | v∈slice f S q ∧ ∀ P∈W, (q,v)∉cartPiece S P}

def few (f : CartesianRing) (g : R) (S : Set Snapshot) (W : Finset (Ideal CartesianRing)) :=
  ∀ q : Triple, eval q.pair g≠0 → (outside f S W q).Finite

open Classical in
lemma skip (b : ¬visible f g (cartPiece S P))
    (z : few f g S (insert P W)) : few f g S W := by
  intro q e
  apply (z q e).subset
  rintro v ⟨s,t⟩
  refine ⟨s,?_⟩
  intro Q d
  rcases Finset.mem_insert.mp d with rfl|d
  · exact fun h => b ⟨(q,v),h,s.2,e⟩
  exact t _ d

open Classical in
lemma restrict (u : visible f g (cartPiece S P)) (p : (cartEquations (cartPiece S P)).IsPrime)
    (j : finiteRates (cartPiece S P)) (z : few f g S (insert P W)) :
    ∃ b, visible f b S ∧ few f b S W := by
  obtain ⟨a,y,l⟩ := j
  refine ⟨g*a,widen (T:=cartPiece S P) (fun _ k => k.1) (focus p u y),?_⟩
  intro q e
  rw [map_mul] at e
  have x := left_ne_zero_of_mul e
  have t := right_ne_zero_of_mul e
  apply ((z q x).union (l q t)).subset
  rintro v ⟨s,b⟩
  by_cases r : (q,v)∈cartPiece S P
  · exact Or.inr r
  left
  refine ⟨s,?_⟩
  intro Q d
  rcases Finset.mem_insert.mp d with rfl|d
  · exact r
  exact b _ d

end
end Three.ManyRates
