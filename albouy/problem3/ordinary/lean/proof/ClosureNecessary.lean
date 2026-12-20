import ClosureClosed

/-! A finite limit of non-axial states still lies in a plane allowed by the equation. -/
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


def plane (F : Normals) (r : Snapshot) := ∃ n : V ℝ, n≠0 ∧ eval n F=0 ∧ Frame.inPlane n r

def limit (S : Set Snapshot) (r : Snapshot) :=
  relative r∈closure (relative '' {t∈S | area t≠0})

lemma carried_iff (a : F.IsHomogeneous d) : relative r∈carried F ↔ plane F r := by
  constructor
  · rintro ⟨n,i,v⟩
    exact ⟨n,nonzero i,i.2,flat_iff.mpr v⟩
  rintro ⟨n,k,g,b⟩
  exact ⟨_,normalized a k g,flat_iff.mp (SpanSpace.scaled b _)⟩

lemma member (v : r∈locus m h F) (t : ¬axial r) : plane F r := by
  unfold axial at t
  push Not at t
  obtain ⟨i,k⟩ := t
  exact ⟨_,k,v.2 i,SpanSpace.axis (Trace.state_plane v.1) i⟩

theorem necessary (a : F.IsHomogeneous d) (b : realLimit (locus m h F) r) : plane F r := by
  apply (carried_iff a).mp
  refine closure_minimal ?_ (closed F) b
  rintro _ ⟨q,⟨k,u⟩,rfl⟩
  exact (carried_iff a).mpr (member k u)

lemma weaken (b : limit S r) : realLimit S r := by
  have a : {t∈S | area t≠0} ⊆ {t∈S | ¬axial t} := fun _ i => ⟨i.1,fun k => i.2 (k 1)⟩
  exact closure_mono (Set.image_mono a) b

lemma itself (v : r∈S) (t : area r≠0) : limit S r :=
  subset_closure (Set.mem_image_of_mem _ (show r∈{s∈S | area s≠0} from ⟨v,t⟩))

end
end Three.Closure
