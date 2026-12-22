import PhaseActualFinal

/-! Equilateral motions on a fixed shell have algebraic rates, for all masses and all spins. -/
namespace Three.PhaseCount
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


lemma common (w : Ruler.At m h ℓ S φ) (a : IsoSample.Equal S) :
    φ ∘ (m.derivative ∘ velocity)=φ (IsoEqual.omega m) • (φ ∘ position) := by
  have e : IsoEqual.Same φ invVar:=by
    intro i j
    rw [Fibre.inverse,Fibre.inverse,(IsoCartesian.read w.valid w.kernel i j).mpr
      (fun r k=>a r k _ _)]
  funext i
  cases i with
  | inl i => exact congrFun (IsoEqual.along m e .x) i
  | inr i => exact congrFun (IsoEqual.along m e .y) i

theorem equal_rates (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (a : IsoSample.Equal S) :
    algebraicRates S := by
  by_contra z
  obtain ⟨U,k,f⟩:=Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U):=⟨s,k⟩
  obtain ⟨F,W,d⟩:=Dilation.actual w u n z (fun i=>f _ (Jacobi.pos_root w.valid i))
  exact d.not_central _ (common w a)

end
end Three.PhaseCount
