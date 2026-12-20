import IncidenceFinal

/-! Each allowed plane contributes every Gram matrix at the given level, even without a primeness hypothesis. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def many (F : Normals) :=
  ∀ W : Set (V ℝ), W.Finite → (∀ u∈W, u≠0) →
    ∃ n : V ℝ, n≠0 ∧ eval n F=0 ∧ ∀ u∈W, u ×₃ n≠0

def flat (m : Data) (h : ℝ) (n : V ℝ) := {r∈m.shell h 0 | Frame.inPlane n r}

lemma flat_level (m : Data) (h : ℝ) (n : V ℝ) : flat m h n ⊆ m.shell h 0 :=
  fun _ k => k.1

lemma flat_persists (m : Data) (h : ℝ) (n : V ℝ) : m.Persists (flat m h n) :=
  SpanSpace.persists (flat_level m h n) (fun _ k _ v i => ⟨v,i n k.2⟩)

lemma flat_gram (m : Data) (h : ℝ) (g : n≠0) : ¬Shape.extra m h 0 (flat m h n) := by
  rintro ⟨f,d,r,v,x⟩
  obtain ⟨t,k,i,j⟩ := SpanSpace.transport v g
  exact x (j ▸ d t ⟨k,i⟩)

lemma flat_sub (m : Data) (h : ℝ) (a : F.IsHomogeneous d) (g : n≠0) (e : eval n F=0) :
    flat m h n ⊆ locus m h F := by
  rintro r ⟨v,i⟩
  refine ⟨v,fun j => ?_⟩
  have b := SpanSpace.columns.mp i
  have k : n ×₃ probe r j=0 := by
    unfold Incidence.probe
    rw [double_cross,dot_comm n,dot_comm n,b,b,zero_smul,zero_smul,sub_zero]
  obtain ⟨t,w⟩ := tilt_real g k
  rw [w,a.eval_smul,e,mul_zero]

end
end Three.Curve
