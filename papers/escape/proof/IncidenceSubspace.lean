import IncidenceReal

/-! Under span inclusion each tested cross product is a multiple of one original cross product. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma determinant (x y : V ℝ) (a b c d : ℝ) :
    (a • x+b • y) ×₃ (c • x+d • y)=(a*d-b*c) • (x ×₃ y) := by
  rw [sum_cross,cross_sum,cross_sum,scaled_cross,scaled_cross,scaled_cross,scaled_cross,
    cross_scaled,cross_scaled,cross_scaled,cross_scaled,cross_self,cross_self,cross_flip y x]
  simp only [smul_zero,zero_add,add_zero,smul_neg,smul_smul,add_smul,neg_smul,sub_eq_add_neg]

theorem probe_under (v : r∈m.shell h 0) (b : below r r₀) :
    ∃ i : Fin 4, ∀ j : Fin 4, ∃ a : ℝ, probe r₀ j=a • probe r i := by
  obtain ⟨i,u⟩ := SpanSpace.basis v.1 (Trace.state_plane v)
  have a (j : Fin 4) := u (Shape.vectors r₀ j) (fun n k => columns.mp (b n k) j)
  obtain ⟨c,d,e⟩ := a 0
  refine ⟨i,fun j => ?_⟩
  obtain ⟨p,q,k⟩ := a j
  refine ⟨c*q-d*p,?_⟩
  unfold probe
  rw [e,k,determinant]

def locus (m : Data) (h : ℝ) (F : Normals) :=
  {r∈m.shell h 0 | ∀ i, eval (probe r i) F=0}

theorem saturated (m : Data) (h : ℝ) {d : ℕ} (g : F.IsHomogeneous d) :
    SpanSpace.saturated m h 0 (locus m h F) := by
  intro r i t v b
  obtain ⟨j,y⟩ := probe_under i.1 b
  refine ⟨v,fun k => ?_⟩
  obtain ⟨a,e⟩ := y k
  rw [e,g.eval_smul,i.2 j,mul_zero]

theorem persists (m : Data) (h : ℝ) {d : ℕ} (g : F.IsHomogeneous d) :
    m.Persists (locus m h F) := SpanSpace.persists (fun _ i => i.1) (saturated m h g)

end
end Three.Incidence
