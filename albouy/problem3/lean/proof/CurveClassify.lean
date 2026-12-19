import CurveInfinite

/-! Real projective directions characterize the prime plane equations. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


theorem exact_iff (m : Data) (h : ℝ) (a : F.IsHomogeneous d) (z : Prime F) :
    (cartEquations (locus m h F)).IsPrime ↔ many F :=
  ⟨fun p => necessary (converse a z.ne_zero p) (Set.Subset.refl _),fun i => (prime m h a z i).1⟩

theorem classify (s : S ⊆ m.shell h ℓ) :
    (m.algebraicOnEnergy h S ∧ m.Persists S ∧ (cartEquations S).IsPrime ∧
      (cartEquations S).height=5) ↔
    ℓ=0 ∧ ∃ F : Normals, Prime F ∧ F.IsHomogeneous F.totalDegree ∧ many F ∧ S=locus m h F := by
  constructor
  · rintro ⟨c,u,p,k⟩
    obtain ⟨g,w⟩ := fifth s p c u k
    obtain ⟨F,f⟩ := w.generator
    have l := w.locus f
    exact ⟨g,F,f.1,f.2.1,necessary w l.subset,l⟩
  rintro ⟨rfl,F,a,b,i,rfl⟩
  exact ⟨Incidence.closed m h F,Incidence.persists m h b,prime m h b a i⟩

end
end Three.Curve
