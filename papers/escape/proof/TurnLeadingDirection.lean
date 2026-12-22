import TurnLeadingScale

/-! Extract a dominant component if either error exceeds the prescribed scale. -/
namespace Three.TurnLeading
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W : E} {n : ℕ} {l i j : K}


omit [CharZero K] [CharZero E] in
lemma dominant (u : Data P H z) (a : Value P x 0) (b : Value P y 0) (s : x/z^n∉P.S) :
    ∃ (W : E) (i j : K), W/z^n∉P.S ∧ Value P W 0 ∧
       Value P (x/W) i ∧ Value P (y/W) j ∧ (i≠0 ∨ j≠0) := by
  have f : x≠0 := by
    intro h
    rw [h,zero_div] at s
    exact s P.S.zero_mem
  by_cases t : y/x∈P.S
  · obtain ⟨v,p⟩:=u.full _ t
    exact ⟨x,1,v,s,a,by rw [div_self f];exact P.one,p,.inl one_ne_zero⟩
  have k : Value P (x/y) 0 := by simpa only [inv_div] using inverse_at_pole t
  have g : y≠0 := by
    intro h
    rw [h,zero_div] at t
    exact t P.S.zero_mem
  have r : y/z^n∉P.S := by
    intro h
    apply s
    rw [show x/z^n=x/y*(y/z^n) by field_simp]
    exact P.S.mul_mem k.reg h
  exact ⟨y,0,1,r,b,k,by rw [div_self g];exact P.one,.inr one_ne_zero⟩

theorem bound (u : Data P H z) (a : Value P x 0) (b : Value P y 0)
    (test : ∀ (W : E) (q : ℚ) (i j : K), 0<q → q<n → W≠0 →
      Value P (z^n/W) 0 → Read P H W x q i → Read P H W y q j → i=0 ∧ j=0) :
    x/z^n ∈ P.S ∧ y/z^n ∈ P.S := by
  by_contra f
  have c : ∃ (W : E) (i j : K), W/z^n∉P.S ∧ Value P W 0 ∧
       Value P (x/W) i ∧ Value P (y/W) j ∧ (i≠0 ∨ j≠0) := by
    by_cases l : x/z^n∈P.S
    · obtain ⟨w,j,i,t,o,h,k,r⟩:=dominant u b a (fun p=>f ⟨l,p⟩)
      exact ⟨w,i,j,t,o,k,h,r.symm⟩
    exact dominant u a b l
  obtain ⟨w,i,j,t,o,h,k,r⟩:=c
  obtain ⟨q,lo,hi,g,d⟩:=early u o t
  obtain ⟨rfl,rfl⟩:=test w q i j lo hi g.nz d (g.read u h) (g.read u k)
  exact r.elim (· rfl) (· rfl)

end
end Three.TurnLeading
