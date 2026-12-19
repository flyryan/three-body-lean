import ClosureList

/-! A finite union has a unique list of distinct factors up to nonzero scalar multiples. -/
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


lemma ideal_of_valid (m : Data) (h : ℝ) (g : valid F) :
    ideal (locus m h F)=Ideal.span {F} :=
  Curve.canonical (g.case m h) g.1 (Set.Subset.refl _)

lemma contains_iff (m : Data) (h : ℝ) (p : valid F) (q : valid G) :
    locus m h F ⊆ locus m h G ↔ Associated F G := by
  constructor
  · intro b
    rw [←Ideal.span_singleton_eq_span_singleton,←ideal_of_valid m h p]
    exact Curve.canonical (p.case m h) q.1 b
  intro k r j
  obtain ⟨u,v⟩ := k.dvd
  refine ⟨j.1,fun i => ?_⟩
  rw [v,map_mul,j.2,zero_mul]

theorem sub_iff (m : Data) (h : ℝ) (p : valid F) (g : family D) :
    locus m h F ⊆ locus m h (product D) ↔ ∃ G∈D, Associated F G := by
  constructor
  · intro b
    obtain ⟨G,t,u⟩ := below_factor m h g (p.case m h).prime
      (fun _ a r j => a r (b j))
    have k := (g.2 _ t).case m h
    refine ⟨G,t,(contains_iff m h p (g.2 _ t)).mp ?_⟩
    intro r i
    have j := (p.case m h).shell i
    exact (cartesian_exact (S:=locus m h G) (fun _ i => (k.shell i).1)
      (fun _ i => (k.shell i).2.1) (physical_closed k.shell k.closed) j.1).mpr
      ⟨j.2.1,fun _ y => u y r i⟩
  rintro ⟨G,t,u⟩
  exact ((contains_iff m h p (g.2 _ t)).mpr u).trans (divides_test m h t)

theorem inclusion (m : Data) (h : ℝ) (f : family D) (g : family E) :
    locus m h (product D) ⊆ locus m h (product E) ↔
      ∀ F∈D, ∃ G∈E, Associated F G := by
  constructor
  · exact fun u _ i => (sub_iff m h (f.2 _ i) g).mp ((divides_test m h i).trans u)
  intro y r k
  obtain ⟨F,i,v⟩ := (union m h f).mp k
  exact (sub_iff m h (f.2 F i) g).mpr (y F i) v

end
end Three.Closure
