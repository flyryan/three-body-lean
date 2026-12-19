import CurveRealize

/-! The exact image of triangles agrees with that of all non-axial states. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def triangleEdges (S : Set Snapshot) := {e : V ℝ | ∃ r∈S, area r≠0 ∧ r.1.c-r.1.b=e}

def planeEdges (S : Set Snapshot) := {e : V ℝ | ∃ r∈S, ¬axial r ∧ r.1.c-r.1.b=e}

def admitted (F : Normals) (e : V ℝ) :=
  e≠0 ∧ ∃ n : V ℝ, n≠0 ∧ eval n F=0 ∧ e ⋆₃ n=0

lemma triangle_subset (S : Set Snapshot) : triangleEdges S ⊆ planeEdges S := by
  rintro e ⟨r,i,a,b⟩
  exact ⟨r,i,fun k => a (k 1),b⟩

lemma allowed (v : e∈planeEdges (locus m h F)) : admitted F e := by
  obtain ⟨r,i,a,rfl⟩ := v
  unfold axial at a
  push Not at a
  obtain ⟨j,d⟩ := a
  exact ⟨sub_ne_zero.mpr i.1.1.1.2.1.symm,_,d,i.2 j,(SpanSpace.axis (Trace.state_plane i.1) j).2.1⟩

theorem edge_image (m : Data) (h : ℝ) (a : F.IsHomogeneous d) :
    triangleEdges (locus m h F)={e | admitted F e} ∧
    planeEdges (locus m h F)={e | admitted F e} := by
  have l : {e | admitted F e} ⊆ triangleEdges (locus m h F) := by
    rintro e ⟨k,n,z,j,b⟩
    obtain ⟨r,i,t,g⟩ := prescribe m h z k b
    exact ⟨r,flat_sub m h a z j i,t,g⟩
  have u : planeEdges (locus m h F) ⊆ {e | admitted F e} := fun _ j => allowed j
  exact ⟨Set.Subset.antisymm ((triangle_subset _).trans u) l,
    Set.Subset.antisymm u (l.trans (triangle_subset _))⟩

end
end Three.Curve
