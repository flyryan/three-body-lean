import LineTableCells

/-! The three readings of one list cannot satisfy the wall comparison. -/
namespace Three.LineTable
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


theorem incompatible
    (t : Charts i D s) (r : ListEq i D s a b c X A F)
    (y : Weights a b c) (p : Ends i D s a b c F 0) (g : b*(a+c)=a*c)
    (m : avg F=form i s a b c 0 (4*(a+c)) (2*(a+c)))
    (v : LineSpread.spread F=i d+i e*s+i f*s^2) : False := by
  obtain ⟨P,rfl,p₀⟩ := p.side
  obtain ⟨R,h,p₁⟩ := p.reverse
  obtain ⟨Q,j,p₂⟩ := p.far
  have left := adjacent t.law t.step t.next r p₀ m v
  have ro : ListEq Q.i D s a b c X A F := by rwa [j]
  have outer := combined (d:=d) (e:=e) (f:=f) t.law t.step t.nonzero ro p₂
    (by rwa [j]) (by rwa [j])
  have l := r.reverse t
  have u := LineSpread.back t.nonzero v
  have n : 1+s⁻¹≠0 := by
    rw [show 1+s⁻¹=(1+s)/s by field_simp [t.nonzero];ring]
    exact div_ne_zero t.next t.nonzero
  have w : avg (fun k => F k/s) =
      form P.i s⁻¹ c b a 0 (4*(c+a)) (2*(c+a)) := by
    rw [avg_div,m,LineSpread.reverse_form a b c t.nonzero t.next]
  rw [←h] at l u w
  have right := adjacent (reverse_law t.law s) (reverse_step t.law t.step t.nonzero)
    n l p₁ w u
  exact LineMoment.conflict left right outer y.left y.middle y.ab y.ac y.bc y.all g

theorem impossible [IsAlgClosed K] {a b c : ℝ} {k : ℝ →+* K}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (t : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X A F)
    (m : Param i s j) (u : avg F∈j.fieldRange) (v : LineSpread.spread F∈j.fieldRange) :
    False := by
  obtain ⟨p,g,e⟩ := LineComplex.harmonic ha hb hc t r m u
  obtain ⟨d,r₁,f,l⟩ := LineSpread.quadratic p m v
  exact incompatible t r (LineCentral.positive ha hb hc k) p g e l

end
end Three.LineTable
