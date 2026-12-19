import ClosureDensity

/-! The complete ordinary closure criterion at a regular state, including all lineups. -/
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


lemma monotone (b : S ⊆ Z) (i : limit S r) : limit Z r := by
  have j : {t∈S | area t≠0} ⊆ {t∈Z | area t≠0} := fun _ v => ⟨b v.1,v.2⟩
  exact closure_mono (Set.image_mono j) i

theorem sufficient (v : r∈m.shell h 0) (a : F.IsHomogeneous d) (g : plane F r) :
    limit (locus m h F) r := by
  obtain ⟨n,b,k,p⟩ := g
  exact monotone (flat_sub m h a b k) (density b ⟨v,p⟩)

theorem criterion (v : r∈m.shell h 0) (a : F.IsHomogeneous d) :
    (limit (locus m h F) r ↔ plane F r) ∧
      (realLimit (locus m h F) r ↔ plane F r) :=
  ⟨⟨fun j => necessary a (weaken j),sufficient v a⟩,
    ⟨necessary a,fun p => weaken (sufficient v a p)⟩⟩

theorem axial_criterion (v : r∈m.shell h 0) (a : F.IsHomogeneous d) (k : axial r) :
    limit (locus m h F) r ↔ admitted F (r.1.c-r.1.b) := by
  rw [(criterion v a).1]
  constructor
  · rintro ⟨n,b,j,g⟩
    exact ⟨sub_ne_zero.mpr v.1.1.2.1.symm,n,b,j,g.2.1⟩
  rintro ⟨z,n,b,j,g⟩
  refine ⟨n,b,j,SpanSpace.columns.mpr ?_⟩
  intro i
  have t := Ruler.x_ne v.1
  obtain ⟨s,d⟩ := tilt_real t (k 1)
  have e : r.1.c-r.1.b=s • Ruler.x r.1.pair := d
  have p : s≠0 := fun q => z (by rw [e,q,zero_smul])
  rw [e,mul_dot] at g
  obtain ⟨u,f⟩ := tilt_real t (k i)
  rw [f,mul_dot,(mul_eq_zero.mp g).resolve_left p,mul_zero]

end
end Three.Closure
