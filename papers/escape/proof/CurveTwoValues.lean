import CurveMany

/-! A sign test for the exact classification. The only algebraic primality hypothesis on the right concerns the ternary form. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


theorem smooth_iff (a : F.IsHomogeneous d) (z : Prime F) : smooth F ↔ changes F :=
  ⟨changes_of_smooth,fun c => smooth_of_many a z (many_of_changes c)⟩

theorem many_iff (a : F.IsHomogeneous d) (z : Prime F) : many F ↔ changes F :=
  ⟨fun i => changes_of_smooth (smooth_of_many a z i),many_of_changes⟩

theorem prime_iff (m : Data) (h : ℝ) (a : F.IsHomogeneous d) (z : Prime F) :
    (cartEquations (locus m h F)).IsPrime ↔ changes F :=
  (exact_iff m h a z).trans (many_iff a z)

theorem two_values (s : S ⊆ m.shell h ℓ) :
    (m.algebraicOnEnergy h S ∧ m.Persists S ∧ (cartEquations S).IsPrime ∧
      (cartEquations S).height=5) ↔
    ℓ=0 ∧ ∃ F : Normals, Prime F ∧ F.IsHomogeneous F.totalDegree ∧ changes F ∧ S=locus m h F := by
  rw [classify s]
  constructor
  · rintro ⟨l,f,p,a,b,i⟩
    exact ⟨l,f,p,a,(many_iff a p).mp b,i⟩
  rintro ⟨l,f,p,a,b,i⟩
  exact ⟨l,f,p,a,many_of_changes b,i⟩

lemma bowl_changes : changes bowl :=
  ⟨⟨up,by norm_num [value,up]⟩,⟨east,by norm_num [value,east]⟩⟩

theorem bowl_case (m : Data) (h : ℝ) : Case m h (locus m h bowl) :=
  converse homogeneous bowl_prime.ne_zero ((prime_iff m h homogeneous bowl_prime).mpr bowl_changes)

end
end Three.Curve
