import IncidenceHomogeneous

/-! A prime generator is homogeneous and determines the whole normal cone by one equation. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma Case.homogeneous (w : Case m h S) (h : ideal S=Ideal.span {F}) :
    F.IsHomogeneous F.totalDegree := by
  have i : F∈ideal S := by rw [h]; exact Ideal.subset_span (Set.mem_singleton F)
  have z (d : ℕ) (j : d<F.totalDegree) : homogeneousComponent d F=0 := by
    by_contra b
    have g := w.component i d
    rw [h] at g
    have y := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp g) b
    exact (not_le_of_gt j) (y.trans (homogeneousComponent_isHomogeneous d F).totalDegree_le)
  have e : homogeneousComponent F.totalDegree F=F := by
    have d := sum_homogeneousComponent F
    rw [Finset.sum_range_succ,Finset.sum_eq_zero
      (fun j k => z j (Finset.mem_range.mp k)),zero_add] at d
    exact d
  have a := homogeneousComponent_isHomogeneous F.totalDegree F
  rw [e] at a
  exact a

def Generator (S : Set Snapshot) (F : Normals) :=
  Prime F ∧ F.IsHomogeneous F.totalDegree ∧ ideal S=Ideal.span {F}

theorem Case.generator (w : Case m h S) : ∃ F, Generator S F := by
  obtain ⟨F,p,e⟩ := w.principal
  exact ⟨F,p,w.homogeneous e,e⟩

lemma Generator.zero (g : Generator S F) (n : V ℝ) :
    cone S n ↔ eval n F=0 := by
  rw [cone,g.2.2,Ideal.span_le,Set.singleton_subset_iff]
  rfl

end
end Three.Incidence
