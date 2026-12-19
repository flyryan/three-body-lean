import GramWitness

/-! Exact threshold for one irreducible family. At zero angular
momentum a single such equation exists precisely when the canonical
rotation-stable enlargement is still proper. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Symmetry Restriction
variable {m : Data} {ℓ : V ℝ} {h : ℝ} {S T : Set Snapshot}

lemma transfer (e : Family.Envelope m h S T) {x : Phase} (k : x∈Shape.ring)
    (v : x∈equationsOf S) : x∈equationsOf T := by
  have i : Ideal.span {x}≤equationsOf S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v)
  apply e.universal _ i _ (Ideal.mem_span_singleton.mpr (dvd_refl x))
  intro ω D a f j
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp j
  rw [prodD a.change.law,fixed a _ k,zero_mul,zero_add]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem whole (s : S ⊆ m.shell h 0) (e : Family.Envelope m h S T) :
    extra m h 0 S ↔ T ⊂ m.shell h 0 := by
  constructor
  · intro k
    apply lt_of_le_of_ne e.level
    intro g
    apply (criterion s).mp k
    intro x a t
    rw [←g]
    exact transfer e a t
  intro j
  apply mono e.sub
  apply witness j e.prime e.closed
  intro ω _
  obtain ⟨D,a⟩ := m.spin ω
  exact ⟨D,a,e.stable _ _ a⟩

theorem zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) : extra m h 0 S ↔ Family.high S := by
  obtain ⟨_,e,_⟩ := Family.envelope s p u
  exact (whole s e).trans (e.proper_iff s p u)

lemma lower (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (u : m.Persists S)
    (k : extra m h ℓ S) : 6 ≤ (cartEquations S).height := by
  apply (ENat.add_one_le_iff (by simp : (5:ℕ∞)≠⊤)).mpr
  by_contra! g
  rw [cartesian_count (m:=m) (fun _ t => (s t).1)] at g
  exact (criterion s).mp k (fun _ _ a => (level_density s l u g).1 ▸ a)

theorem nonzero (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) : extra m h ℓ S ↔ 6≤(cartEquations S).height := by
  refine ⟨lower s l u,?_⟩
  intro k
  obtain ⟨D,a⟩ := m.spin ℓ
  obtain ⟨T,b,g⟩ := Family.step a s (cross_self _) p u
  have t : T ⊂ m.shell h ℓ := by
    refine lt_of_le_of_ne b.level ?_
    intro e
    have j := k.trans b.bound
    rw [e,(m.shell_real h ℓ).2.2.2.2] at j
    norm_num at j
  have w : Maintains D (equationsOf T) := by rw [g];exact core_stable _ _
  apply mono b.sub
  apply (criterion b.level).mpr
  intro z
  obtain ⟨_,c⟩ := point b.level z
  exact Symmetry.Gram.Coordinates.axial c ((same_prime b.level).mp b.prime)
    ((same_prime (Set.Subset.refl (m.shell h ℓ))).mp (m.shell_real h ℓ).2.2.2.1)
    (strict t b.closed) pair l (direction (level_below (Set.Subset.refl _))) (action a w) z

#print axioms zero
#print axioms nonzero
end
end Three.RealPhase.Data.Shape
