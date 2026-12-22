import LineComplexConflict

/-! The smaller binary leading term is ruled out for every ordered positive triple. -/
namespace Three.LineComplex
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s : E} {i : K →+* E} {a b c : ℝ} {w : ℚ}
  {A B R t U V : K} {F X Y : Fin (n+1) → E} {k : ℝ →+* K}


theorem flat [IsAlgClosed K]
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (t : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X Y F)
    (z : Ends i D s (k a) (k b) (k c) F w)
    (m : avg F=form i s (k a) (k b) (k c) (w:K) U V)
    (h : LineWall.Means (k a) (k b) (k c) (w:K) U V) :
    w=0 ∧ b*(a+c)=a*c ∧ U=k (4*(a+c)) ∧ V=k (2*(a+c)) := by
  obtain ⟨P,_,g⟩ := z.far
  have l : 0≤(w:ℝ) := by exact_mod_cast g.nonneg
  have q : 0<(w:ℝ) → (a-c)*(5*a-4*b+5*c)=0 := by
    intro p
    apply k.injective
    simpa only [map_mul,map_sub,map_add,map_ofNat,map_zero] using g.resonance (by exact_mod_cast p)
  have y : 0<(w:ℝ) → a=c → 2*b<a →
      3*(w:ℝ)*(3*b^2+6*a*b+2*a^2)=(a-2*b)*(b+2*a) := by
    rintro _ rfl u
    exact symmetric ha hb u t r m
  rw [←map_ratCast k w] at h
  obtain ⟨f,d⟩ := LineWall.reduction ha hb hc l h q y
  exact ⟨by exact_mod_cast f,d⟩

theorem harmonic [IsAlgClosed K] {j : FieldOf K →+* E}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (t : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X Y F)
    (v : Param i s j) (u : avg F∈j.fieldRange) :
    Ends i D s (k a) (k b) (k c) F 0 ∧ k b*(k a+k c)=k a*k c ∧
    avg F=form i s (k a) (k b) (k c) 0 (4*(k a+k c)) (2*(k a+k c)) := by
  obtain ⟨w,U,V,z,m,h⟩ :=
    LineIdentity.simultaneous r t (LineCentral.positive ha hb hc k) v u
  obtain ⟨rfl,g,rfl,rfl⟩ := flat ha hb hc t r z m h
  exact ⟨z,by simpa only [map_mul,map_add] using congrArg k g,
    by simpa only [map_mul,map_add,map_ofNat,Rat.cast_zero] using m⟩

end
end Three.LineComplex
