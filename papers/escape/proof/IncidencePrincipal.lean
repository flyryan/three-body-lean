import IncidenceLift

/-! The ideal of area-vector identities is a nonzero prime of height one, and hence has a single prime polynomial generator. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {K : Ideal Normals} {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}


lemma Case.witness (w : Case m h S) : ∃ F∈ideal S, atArea F≠0 := by
  have h₅ : (cartEquations S).height=5 := by rw [w.k,w.d];norm_num
  obtain ⟨F,a,d⟩ := (fifth_necessary w.shell w.prime h₅ w.flow).2.2
  refine ⟨F,?_,area_nz a⟩
  change atArea F∈positionEquations S
  intro r j
  rw [Triple.pair,eval_area]
  simpa only [one_smul] using d r j 1

theorem Case.height (w : Case m h S) : (ideal S).height=1 := by
  obtain ⟨F,y,n⟩ := w.witness
  let _ := w.primeNormals
  have b : Ideal.span {F} ≤ ideal S := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr y)
  obtain ⟨K,j,l⟩ := Ideal.exists_minimalPrimes_le b
  have u := w.no_smaller j.1.1 l (j.1.2 (Ideal.subset_span (Set.mem_singleton F))) n
  have lower : 1≤(ideal S).height := by
    have a : ideal S≠⊥ := by
      intro f
      rw [f,Ideal.mem_bot] at y
      exact n (by rw [y,map_zero])
    exact le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr a))
  rw [u] at j
  exact le_antisymm (by simpa using Ideal.height_le_encard_of_mem_minimalPrimes_span j) lower

theorem Case.principal (w : Case m h S) :
    ∃ F : Normals, Prime F ∧ ideal S=Ideal.span {F} := by
  let _ := w.primeNormals
  obtain ⟨F,b⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one w.height).principal
  change ideal S=Ideal.span {F} at b
  have y := w.primeNormals
  have z : F≠0 := by
    intro e
    have k := w.height
    rw [b,e,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.height_bot] at k
    norm_num at k
  rw [b] at y
  exact ⟨F,(Ideal.span_singleton_prime z).mp y,b⟩

end
end Three.Incidence
