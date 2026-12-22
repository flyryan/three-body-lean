import TurnFiniteSums

/-! Regularity off the origin and the residue sign on the three cubic roots. -/
namespace Three.TurnFinite
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E}


def Off (i : K →+* E) (R x : E) :=
  ∀ r : K, r≠0 → ∃ P : LineValue.Point K E, P.i=i ∧ Value P R r ∧ x∈P.S

def Cubes (i : K →+* E) (R x : E) :=
  ∀ r : K, r^3=8 → ∃ (P : LineValue.Point K E) (q : ℚ),
    P.i=i ∧ Value P R r ∧ 0≤q ∧ Value P x (24*N r*(q:K))

omit [CharZero K] [CharZero E] in
theorem rational (m : Param i R j) (f : y∈j.fieldRange) :
    clear R y ∈j.fieldRange := by
  have n : R∈j.fieldRange:=⟨_,m.var⟩
  exact j.fieldRange.mul_mem (j.fieldRange.mul_mem
    (j.fieldRange.sub_mem (j.fieldRange.pow_mem n 3) (by simp))
    (j.fieldRange.sub_mem (j.fieldRange.pow_mem n 2) j.fieldRange.one_mem)) f

omit [CharZero K] [CharZero E] in
theorem parameter (g : Data P (logD D (R-P.i r)) (R-P.i r)) : Value P R r := by
  simpa using g.vanish.add (P.const r)

theorem regular (s : Family i D R e γ T S h F) (m : Param i R j) (c : Charts i D R)
    (y₀ : logs (logD D R) F ∈j.fieldRange) (x₀ : total F∈j.fieldRange) :
    Off i R (total F) ∧ Off i R (clear R (logs (logD D R) F)) ∧
    Cubes i R (clear R (logs (logD D R) F)) := by
  refine ⟨?_,?_,?_⟩
  · intro a n
    obtain ⟨P,rfl,g⟩:=c.place a
    exact ⟨P,rfl,parameter g,remove m (parameter g) x₀ (bounds s n g).1⟩
  · intro a n
    obtain ⟨P,rfl,g⟩:=c.place a
    exact ⟨P,rfl,parameter g,remove m (parameter g) (rational m y₀) (bounds s n g).2⟩
  · intro a k
    have n : a≠0:=fun p=>by norm_num [p] at k
    obtain ⟨P,rfl,g⟩:=c.place a
    obtain ⟨q,l,w⟩:=roots s n g k
    exact ⟨P,q,rfl,parameter g,l,w⟩

end
end Three.TurnFinite
