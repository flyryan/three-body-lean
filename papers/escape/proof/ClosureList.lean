import ClosureComponents

/-! Read off one normal form for each minimal component of a pure family of height five. -/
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


def pure (S : Set Snapshot) :=
  S.Nonempty ∧ ∀ Q∈(cartEquations S).minimalPrimes, Q.height=5

lemma read_component (s : S ⊆ m.shell h ℓ) (i : m.algebraicOnEnergy h S) (u : m.Persists S)
    (t : pure S) (q : Q∈(cartEquations S).minimalPrimes) :
    ℓ=0 ∧ ∃ F : Normals, valid F ∧ cartPiece S Q=locus m h F := by
  have c := cartPiece_equations s q
  obtain ⟨l,F,b,d,v,w⟩ := (two_values (cartPiece_sub s Q)).mp ⟨piece_closed s i q,
    Shape.persists s u q,by rw [c];exact q.1.1,by rw [c];exact t.2 _ q⟩
  exact ⟨l,F,⟨b,d,v⟩,w⟩

theorem collect (s : S ⊆ m.shell h ℓ) (i : m.algebraicOnEnergy h S) (u : m.Persists S)
    (t : pure S) :
    ℓ=0 ∧ ∃ D, family D ∧ S=locus m h (product D) := by
  classical
  obtain ⟨r,j⟩ := t.1
  obtain ⟨Q,q,_⟩ := cartPiece_cover j
  refine ⟨(read_component s i u t q).1,?_⟩
  let W := (cartEquations S).minimalPrimes
  have w := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (cartEquations S)
  choose! f v b using fun J (l : J∈W) => (read_component s i u t l).2
  let D := w.toFinset.image f
  have a (J) (l : J∈W) : f J∈D := Finset.mem_image_of_mem _ (w.mem_toFinset.mpr l)
  have g : family D := by
    refine ⟨⟨_,a _ q⟩,?_⟩
    intro F k
    obtain ⟨J,l,rfl⟩ := Finset.mem_image.mp k
    exact v J (w.mem_toFinset.mp l)
  refine ⟨D,g,?_⟩
  ext r
  rw [union m h g]
  constructor
  · intro k
    obtain ⟨J,l,e⟩ := cartPiece_cover k
    exact ⟨_,a J l,(b J l) ▸ e⟩
  rintro ⟨F,k,z⟩
  obtain ⟨J,l,rfl⟩ := Finset.mem_image.mp k
  rw [←b J (w.mem_toFinset.mp l)] at z
  exact z.1

end
end Three.Closure
