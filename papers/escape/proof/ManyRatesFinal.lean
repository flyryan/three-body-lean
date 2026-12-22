import ManyRatesCover

/-! Selection of a preserved prime component with generically unconstrained rate. -/
namespace Three.ManyRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S T : Set Snapshot} {r : Snapshot}
  {q v : Triple} {P : Ideal CartesianRing} {f : CartesianRing} {g a : R}
  {W : Finset (Ideal CartesianRing)}


theorem select (s : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (e : ∃ r∈S, eval (cartVars r) f≠0) (z : large f S) :
    ∃ T ⊆ S, (cartEquations T).IsPrime ∧ m.algebraicOnEnergy h T ∧ m.Persists T ∧
      (∃ r∈T, eval (cartVars r) f≠0) ∧ ¬algebraicRates T := by
  classical
  have w := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (cartEquations S)
  have k : ∀ P∈w.toFinset, P∈(cartEquations S).minimalPrimes :=
    fun _ a => w.mem_toFinset.mp a
  have b : visible f 1 S := by
    obtain ⟨r,l,t⟩ := e
    exact ⟨r,l,t,by rw [map_one]; exact one_ne_zero⟩
  have y : few f 1 S w.toFinset := by
    intro q _
    apply Set.finite_empty.subset
    intro v a
    obtain ⟨P,d,t⟩ := cartPiece_cover a.1.1
    exact False.elim (a.2 P (w.mem_toFinset.mpr d) t)
  obtain ⟨P,g,r,j⟩ := choose_prime s z k b y
  have a := k P g
  refine ⟨cartPiece S P,fun _ l => l.1,?_,piece_closed s c a,(persists_pieces s c).mp u P a,r,j⟩
  rw [cartPiece_equations s a]
  exact a.1.1

end
end Three.ManyRates
