import ClosureForms

/-! The minimal primes of the union are exactly the ideals of the factors. -/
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


lemma below_factor (m : Data) (h : ℝ) (g : family D) (p : Q.IsPrime)
    (u : cartEquations (locus m h (product D))≤Q) :
    ∃ F∈D, cartEquations (locus m h F)≤Q := by
  classical
  by_contra! b
  have y (F) (i : F∈D) : ∃ f∈cartEquations (locus m h F), f∉Q := Set.not_subset.mp (b F i)
  choose! w k j using y
  have t : ∏ F∈D, w F∈Q := by
    apply u
    intro r v
    obtain ⟨F,i,z⟩ := (union m h g).mp v
    rw [map_prod]
    exact Finset.prod_eq_zero i (k F i r z)
  obtain ⟨F,i,l⟩ := Ideal.IsPrime.prod_mem_iff.mp t
  exact j F i l

lemma dominated (p : Q.IsPrime) (u : J.IsPrime) (a : J≤Q)
    (k : J.height=5) (g : Q.height=5) : Q=J := by
  by_contra b
  have y := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne a (Ne.symm b))
  rw [g,k] at y
  norm_num at y

theorem components (m : Data) (h : ℝ) (g : family D) :
    Q∈(cartEquations (locus m h (product D))).minimalPrimes ↔
      ∃ F∈D, Q=cartEquations (locus m h F) := by
  constructor
  · intro v
    obtain ⟨F,i,j⟩ := below_factor m h g v.1.1 v.1.2
    have y := ((g.2 _ i).case m h).prime
    have t : cartEquations (locus m h (product D))≤cartEquations (locus m h F) :=
      fun _ a r b => a r (divides_test m h i b)
    exact ⟨F,i,le_antisymm (v.2 ⟨y,t⟩ j) j⟩
  rintro ⟨F,i,rfl⟩
  have k := g.2 _ i
  have p := (k.case m h).prime
  refine ⟨⟨p,fun _ c r b => c r (divides_test m h i b)⟩,?_⟩
  intro J v b
  obtain ⟨G,l,t⟩ := below_factor m h g v.1 v.2
  have z := g.2 _ l
  exact (dominated p (z.case m h).prime (t.trans b) (z.height m h) (k.height m h)).le.trans t

end
end Three.Closure
