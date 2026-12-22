import ClosureOdd

/-! A finite nonempty product of irreducible sign-changing forms. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve Sphere MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}
  {D E : Finset Normals} {G : Normals} {J : Ideal CartesianRing}


def valid (F : Normals) := Prime F ∧ F.IsHomogeneous F.totalDegree ∧ changes F

def family (D : Finset Normals) := D.Nonempty ∧ ∀ F∈D, valid F

def product (D : Finset Normals) : Normals := ∏ F∈D, F

lemma family.hom (g : family D) :
    (product D).IsHomogeneous (∑ F∈D, F.totalDegree) :=
  IsHomogeneous.prod D (fun F => F) (fun F => F.totalDegree) (fun _ i => (g.2 _ i).2.1)

lemma valid.case (g : valid F) (m : Data) (h : ℝ) : Case m h (locus m h F) :=
  converse g.2.1 g.1.ne_zero ((prime_iff m h g.2.1 g.1).mpr g.2.2)

lemma valid.height (g : valid F) (m : Data) (h : ℝ) :
    (cartEquations (locus m h F)).height=5 := by
  have v := g.case m h
  rw [v.k,v.d]
  norm_num

lemma divides_test (m : Data) (h : ℝ) (i : F∈D) :
    locus m h F ⊆ locus m h (product D) := by
  intro r v
  refine ⟨v.1,fun k => ?_⟩
  rw [product,map_prod]
  exact Finset.prod_eq_zero i (v.2 k)

theorem union (m : Data) (h : ℝ) (g : family D) :
    r∈locus m h (product D) ↔ ∃ F∈D, r∈locus m h F := by
  constructor
  · intro v
    obtain ⟨i,k⟩ := probe_under (r₀:=r) v.1 (fun _ u => u)
    have c := v.2 i
    rw [product,map_prod,Finset.prod_eq_zero_iff] at c
    obtain ⟨F,j,b⟩ := c
    refine ⟨F,j,v.1,fun t => ?_⟩
    obtain ⟨p,u⟩ := k t
    rw [u,(g.2 F j).2.1.eval_smul,b,mul_zero]
  rintro ⟨_,i,j⟩
  exact divides_test m h i j

end
end Three.Closure
