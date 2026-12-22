import TurnGlobalFinal

/-! Embedding and descent of the simultaneous shape equations. -/
namespace Three.TurnGalois
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum LineConjugates
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}
open scoped Classical


omit [CharZero E] in
theorem mapped {L : Type*} [Field L] {U : L → L} {e γ T S h : E}
    (g : E →+* L) (l : Law D) (u : Law U) (c : ∀ x, g (D x)=U (g x)) :
    TurnShape.System U (g R) (g w) (g β) (g e) (g γ) (g T) (g S) (g h) ↔
    TurnShape.System D R w β e γ T S h := by
  have ne (x : E) : g x≠0 ↔ x≠0 := map_ne_zero g
  have eq (x y : E) : g x=g y ↔ x=y := g.injective.eq_iff
  constructor
  · intro p
    refine ⟨l,?_,(ne _).mp p.nr,(ne _).mp p.nw,?_,(ne _).mp p.nb,?_,?_,?_⟩
    · rw [←eq,c,map_one,p.step]
    · rw [←ne,N,map_sub,map_pow,map_one]
      exact p.nn
    · apply g.injective
      simpa only [pull,spin,N,map_mul,map_sub,map_div₀,map_pow,map_one,map_ofNat,c] using p.speed
    · apply g.injective
      simpa only [N,map_mul,map_sub,map_add,map_div₀,map_pow,map_one,map_ofNat,c] using p.radial
    · apply g.injective
      simpa only [metric, cost, sizeRate,N,map_mul,map_add,map_sub,map_div₀,map_pow,
        map_one,map_ofNat,c] using p.energy
  · intro p
    refine ⟨u,?_,(ne _).mpr p.nr,(ne _).mpr p.nw,?_,(ne _).mpr p.nb,?_,?_,?_⟩
    · rw [←c,p.step,map_one]
    · simpa only [N,map_sub,map_pow,map_one] using (ne _).mpr p.nn
    · simpa only [pull,spin,N,map_mul,map_sub,map_div₀,map_pow,map_one,map_ofNat,c]
        using congrArg g p.speed
    · simpa only [N,map_mul,map_sub,map_add,map_div₀,map_pow,map_one,map_ofNat,c]
        using congrArg g p.radial
    · simpa only [metric,cost,sizeRate,N,map_mul,map_sub,map_add,map_div₀,map_pow,
        map_one,map_ofNat,c] using congrArg g p.energy

end
end Three.TurnGalois
