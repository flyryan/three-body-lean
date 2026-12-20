import CurveSix

/-! Finitely many fixed planes suffice to account for all components of height six in a family satisfying a normal restriction. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma parallel (a : area r≠0) (x : Frame.inPlane e r) (y : Frame.inPlane n r) :
    e ×₃ n=0 := by
  have p {v : V ℝ} (g : Frame.inPlane v r) : area r ×₃ v=0 := by
    rw [cross_flip,SpanSpace.parallel g,neg_zero]
  obtain ⟨t,i⟩ := tilt_real a (p x)
  rw [i,scaled_cross,p y,smul_zero]

lemma normals (s : S ⊆ m.shell h 0) (u : m.Persists S) (b : planeRelation S) :
    ∃ W : Set (V ℝ), W.Finite ∧ (∀ n∈W, n≠0) ∧
      ∀ Q, sizeSix S Q → ∃ n∈W, ∀ r∈cartPiece S Q, Frame.inPlane n r := by
  classical
  have k (Q) (i : sizeSix S Q) : onePlane (cartPiece S Q) := by
    have e := cartPiece_equations s i.1
    exact six_plane (cartPiece_sub s Q) (by rw [e];exact i.1.1.1) (by rw [e];exact i.2)
      (Shape.persists s u i.1) (plane_sub (fun _ j => j.1) b)
  let T := {Q | sizeSix S Q}
  have l : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (cartEquations S)).subset
    (fun _ j => j.1)
  let : Finite T := l.to_subtype
  choose a p q using fun Q : T => k Q.val Q.property
  refine ⟨Set.range a,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact p j
  exact fun Q i => ⟨_,Set.mem_range_self (f:=a) ⟨Q,i⟩,q ⟨Q,i⟩⟩

end
end Three.Curve
