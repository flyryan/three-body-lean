import ManyRatesDrop

/-! Infinitely many surviving velocities force a component with the same property generically. -/
namespace Three.ManyRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S T : Set Snapshot} {r : Snapshot}
  {q v : Triple} {P : Ideal CartesianRing} {f : CartesianRing} {g a : R}
  {W : Finset (Ideal CartesianRing)}


lemma choose_prime (s : S ⊆ m.shell h ℓ) (big : large f S)
    (w : ∀ P∈W, P∈(cartEquations S).minimalPrimes)
    (u : visible f g S) (z : few f g S W) :
    ∃ P∈W, (∃ r∈cartPiece S P, eval (cartVars r) f≠0) ∧ ¬algebraicRates (cartPiece S P) := by
  classical
  induction W using Finset.induction_on generalizing g with
  | empty =>
    obtain ⟨⟨q,v⟩,b,e,t⟩ := u
    exfalso
    apply big q ⟨v,b,e⟩
    apply (z q t).subset
    exact fun _ j => ⟨j,fun _ n => (Finset.notMem_empty _ n).elim⟩
  | @insert P W _ ih =>
    have j := w P (Finset.mem_insert_self P W)
    have t := fun Q (l : Q∈W) => w Q (Finset.mem_insert_of_mem l)
    have good : (cartEquations (cartPiece S P)).IsPrime := by
      rw [cartPiece_equations s j]
      exact j.1.1
    by_cases d : visible f g (cartPiece S P)
    · by_cases b : algebraicRates (cartPiece S P)
      · obtain ⟨a,y,l⟩ := restrict d good (rates_finite (cartPiece_sub s P) good b) z
        obtain ⟨Q,k,e⟩ := ih t y l
        exact ⟨Q,Finset.mem_insert_of_mem k,e⟩
      obtain ⟨r,k,e,_⟩ := d
      exact ⟨P,Finset.mem_insert_self _ _,⟨r,k,e⟩,b⟩
    obtain ⟨Q,k,e⟩ := ih t u (skip d z)
    exact ⟨Q,Finset.mem_insert_of_mem k,e⟩

end
end Three.ManyRates
