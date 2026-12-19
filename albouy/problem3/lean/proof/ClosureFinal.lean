import ClosureUnique

/-! A classification with no primality assumption on the input family. Repeated scalar multiples of factors can be discarded. -/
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


theorem realize (m : Data) (h : ℝ) (g : family D) :
    pure (locus m h (product D)) := by
  obtain ⟨F,i⟩ := g.1
  obtain ⟨r,j,_⟩ := ((g.2 F i).case m h).tri
  refine ⟨⟨r,divides_test m h i j⟩,?_⟩
  intro Q v
  obtain ⟨G,l,rfl⟩ := (components m h g).mp v
  exact (g.2 G l).height m h

theorem classify (s : S ⊆ m.shell h ℓ) :
    (m.algebraicOnEnergy h S ∧ m.Persists S ∧ pure S) ↔
      ℓ=0 ∧ ∃ D, family D ∧ S=locus m h (product D) := by
  constructor
  · exact fun ⟨c,u,t⟩ => collect s c u t
  rintro ⟨rfl,D,g,rfl⟩
  exact ⟨Incidence.closed m h _,Incidence.persists m h g.hom,realize m h g⟩

theorem compare (m : Data) (h : ℝ) (f : family D) (g : family E) :
    locus m h (product D)=locus m h (product E) ↔
      (∀ F∈D, ∃ G∈E, Associated F G) ∧ (∀ G∈E, ∃ F∈D, Associated G F) := by
  rw [Set.Subset.antisymm_iff,inclusion m h f g,inclusion m h g f]

theorem approximable (g : family D) (j : r∈locus m h (product D)) :
    limit (locus m h (product D)) r ↔ ∃ F∈D, admitted F (r.1.c-r.1.b) := by
  rw [edge j g.hom]
  constructor
  · rintro ⟨k,n,u,e,v⟩
    rw [product,map_prod,Finset.prod_eq_zero_iff] at e
    obtain ⟨F,l,p⟩ := e
    exact ⟨F,l,k,n,u,p,v⟩
  rintro ⟨F,l,k,n,u,e,v⟩
  refine ⟨k,n,u,?_,v⟩
  rw [product,map_prod]
  exact Finset.prod_eq_zero l e

end
end Three.Closure
