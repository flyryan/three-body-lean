import ClosureExact

/-! For a member of the family the second edge alone determines ordinary approximability. -/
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


theorem edge (j : r∈locus m h F) (a : F.IsHomogeneous d) :
    limit (locus m h F) r ↔ admitted F (r.1.c-r.1.b) := by
  by_cases t : axial r
  · exact axial_criterion j.1 a t
  exact iff_of_true (sufficient j.1 a (member j t)) (allowed ⟨r,j,t,rfl⟩)

theorem quadratic (j : r∈locus m h bowl) :
    limit (locus m h bowl) r ↔
      (r.1.c-r.1.b) 2^2≤(r.1.c-r.1.b) 0^2+(r.1.c-r.1.b) 1^2 := by
  rw [edge j homogeneous]
  exact ⟨fun ⟨_,_,k,i,g⟩ => restriction k i g,normal (sub_ne_zero.mpr j.1.1.1.2.1.symm)⟩

theorem all_lines (m : Data) (h : ℝ) (a : F.IsHomogeneous d) (f : eval 0 F=0) :
    (∀ r∈locus m h F, limit (locus m h F) r) ↔ (∀ e : V ℝ, e≠0 → admitted F e) := by
  constructor
  · intro t e z
    obtain ⟨r,i,_,g⟩ := every_line m h f z
    rw [←g]
    exact (edge i a).mp (t _ i)
  intro u r j
  exact (edge j a).mpr (u _ (sub_ne_zero.mpr j.1.1.1.2.1.symm))

end
end Three.Closure
