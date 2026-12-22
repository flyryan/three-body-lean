import ClosureNormals

/-! The union of supported subspaces with unit normals in a closed zero locus is closed in ordinary coordinates. -/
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


def carried (F : Normals) : Set State :=
  {r | ∃ n∈unitZeros F, Flat n r.1 ∧ Flat n r.2}

lemma vanishing {A : Type} [TopologicalSpace A] {n : A → V ℝ} {p : A → Point}
    (k : Continuous n) (v : Continuous p) :
    IsClosed {a | Flat (n a) (p a)} := by
  have x : Continuous (fun a => Ruler.x (p a)) :=
    continuous_pi fun i => (continuous_apply (Sum.inl i)).comp v
  have y : Continuous (fun a => Ruler.y (p a)) :=
    continuous_pi fun i => (continuous_apply (Sum.inr i)).comp v
  have d (f : A → V ℝ) (u : Continuous f) : IsClosed {a | n a ⋆₃ f a=0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr (fun _ => Frame.cDot k.continuousAt
      u.continuousAt)) continuous_const
  exact (d _ x).inter (d _ y)

lemma closed (F : Normals) : IsClosed (carried F) := by
  let _ : CompactSpace (unitZeros F) := isCompact_iff_compactSpace.mp (compact F)
  let T := {p : State × (unitZeros F) | Flat p.2.val p.1.1 ∧ Flat p.2.val p.1.2}
  have d : IsClosed T := by
    have a : Continuous (fun p : State × (unitZeros F) => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (vanishing a (continuous_fst.comp continuous_fst)).inter
      (vanishing a (continuous_snd.comp continuous_fst))
  have j : carried F=Prod.fst '' T := by
    ext x
    constructor
    · rintro ⟨n,i,k⟩
      exact ⟨(x,⟨n,i⟩),k,rfl⟩
    rintro ⟨⟨r,n⟩,v,rfl⟩
    exact ⟨n.val,n.property,v⟩
  rw [j]
  exact isClosedMap_fst_of_compactSpace _ d

lemma flat_iff : Frame.inPlane n r ↔ Flat n r.1.pair ∧ Flat n r.2.pair := by
  change (_ ⋆₃ n=0 ∧ _ ⋆₃ n=0 ∧ _ ⋆₃ n=0 ∧ _ ⋆₃ n=0) ↔
    (n ⋆₃ (r.1.b-r.1.a)=0 ∧ n ⋆₃ (r.1.c-r.1.b)=0) ∧
      n ⋆₃ (r.2.b-r.2.a)=0 ∧ n ⋆₃ (r.2.c-r.2.b)=0
  simp only [dot_comm n,and_assoc]

end
end Three.Closure
