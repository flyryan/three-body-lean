import TurnCubeFinal

/-! The pole correction is a real number even when the angular scale is not real. -/
namespace Three.TurnCount
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnModel TurnSum TurnTotal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A B C I J M : ℕ}
open scoped Classical


def bend (α : ℝ) (T : K) : ℝ :=
  if T=0 then -2-α/36 else -(α+8)/36

omit [CharZero E] in
theorem pole (g : k α*(γ-1)=8) (t : TurnAway.Axis T S) :
    TurnOdd.p2 γ T S=k (2*bend α T) := by
  have y : TurnRoots.polar T S ≠ 0 := by
    have v : T-S≠0:=by rcases t with ⟨w,rfl⟩|⟨rfl,w⟩ <;> simpa using w
    exact div_ne_zero (by norm_num) v
  rw [TurnOdd.p2,div_eq_iff y]
  rcases t with ⟨n,rfl⟩|⟨rfl,n⟩
  · rw [(TurnFifth.base g n).1,bend,ite_eq_right n]
    simp only [map_mul,map_add,map_div₀,map_neg,map_ofNat]
    ring
  · rw [(TurnFifth.altitude g n).1,bend,ite_eq_left rfl]
    simp only [map_mul,map_sub,map_div₀,map_neg,map_ofNat]
    ring

def quadratic (α : ℝ) (T : K) (A B C : ℕ) :=
  ↑A*(α/8)+↑B*TurnFive.byy α+↑C*(2*bend α T)

omit [CharZero E] in
theorem mapped (g : k α*(γ-1)=8) (t : TurnAway.Axis T S) :
    TurnSum.second (k α) γ T S A B C=k (quadratic α T A B C) := by
  rw [TurnSum.second,pole g t,quadratic]
  simp only [TurnFive.byy,map_mul,map_sub,map_add,map_div₀,map_ofNat,map_natCast]

end
end Three.TurnCount
