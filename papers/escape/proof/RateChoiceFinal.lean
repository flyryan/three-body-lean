import RateChoiceOne

/-! A proper drop from six in the height difference gives an actual free interval. -/
namespace Three.RateChoice
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateWidth
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


theorem all (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S)
    (p : (cartEquations S).IsPrime) :
    (∃ i,generic S i) ↔ (cartEquations S).height≠(positionEquations S).height+6 := by
  rw [ne_eq,rates_iff p,algebraicRates,not_forall]
  exact exists_congr (criterion u a p)

theorem finite_or_interval (k : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (a : m.algebraicOnEnergy h S) :
    (∃ i,generic S i) ↔ ¬finiteRates S :=
  (all (fun _ e=>(k e).1) a p).trans (not_congr (RateFinite.iff_height k p a)).symm

end
end Three.RateChoice
