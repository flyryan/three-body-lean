import CurveCover

/-! Infinitely many real projective normal directions force a genuine height-five component. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


theorem component (m : Data) (h : ℝ) (a : F.IsHomogeneous d) (z : F≠0) (i : many F) :
    ∃ Q∈(cartEquations (locus m h F)).minimalPrimes, Q.height=5 := by
  have s : locus m h F ⊆ m.shell h 0 := fun _ b => b.1
  have u := Incidence.persists m h a
  have p := Incidence.relation m h a z
  rcases fifth_or_six (plane_proper s p) (Incidence.closed m h F) u with y|⟨_,_,Q,k,e,_⟩
  · obtain ⟨W,f,g,l⟩ := normals s u p
    obtain ⟨n,b,v,j⟩ := i W f g
    obtain ⟨Q,k,r,t,x,w⟩ := represents y b (flat_sub m h a b v)
    obtain ⟨e,h₀,c⟩ := l Q k
    exact False.elim (j e h₀ (parallel x (c r t) w))
  exact ⟨Q,k,e⟩

lemma reverse (y : Case m h S) (b : Prime F) (j : S ⊆ locus m h F) :
    locus m h F ⊆ S := by
  obtain ⟨G,g⟩ := y.generator
  have d := y.unique g b (fun r i => (j i).2 1)
  obtain ⟨P,l⟩ := d.dvd'
  rw [y.locus g]
  intro r k
  refine ⟨k.1,fun i => ?_⟩
  rw [l,map_mul,k.2 i,zero_mul]

theorem prime (m : Data) (h : ℝ) (a : F.IsHomogeneous d) (z : Prime F) (i : many F) :
    (cartEquations (locus m h F)).IsPrime ∧ (cartEquations (locus m h F)).height=5 := by
  have s : locus m h F ⊆ m.shell h 0 := fun _ b => b.1
  obtain ⟨Q,q,v⟩ := component m h a z.ne_zero i
  have k := cartPiece_equations s q
  have p := (fifth (cartPiece_sub s Q) (by rw [k];exact q.1.1)
    (piece_closed s (Incidence.closed m h F) q) (Shape.persists s (Incidence.persists m h a) q)
    (by rw [k,v])).2
  have g : locus m h F=cartPiece (locus m h F) Q :=
    Set.Subset.antisymm (reverse p z (fun _ j => j.1)) (fun _ j => j.1)
  rw [g,k]
  exact ⟨q.1.1,v⟩

end
end Three.Curve
