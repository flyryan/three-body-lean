import RadialFlipOther

/-! The two inverse images of the radial point impose separate residue equations. -/
namespace Three.RadialFlip
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm RadialPlace
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {s : E} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E] {α γ H A B C : ℝ}

theorem finite [IsAlgClosed K] (base : Base R j) (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (o : α≠γ) (pos : 0<H) (q : r^2=normSq s (i (k α)) (i (k H)))
    (eq : D x=body (i.comp k) (s+i (k α)) (s+i (k γ)) r
      (i (k A)) (i (k B)) (i (k C)) p) : B=0 := by
  have ch:=LinePlaces.charts m base.finite d t f
  obtain ⟨P,rfl,g⟩:=ch.place (-k γ)
  rw [map_neg,sub_neg_eq_add] at g
  have v₀ : Value P (s+P.i (k α)) (k α-k γ) := by
    have e:=g.vanish.add (P.const (k α-k γ))
    rw [map_sub,zero_add,show s+P.i (k γ)+(P.i (k α)-P.i (k γ))=s+P.i (k α) by ring] at e
    exact e
  have p₀ : (k α-k γ)^2+k H≠0 := by
    rw [←map_sub,←map_pow,←map_add,_root_.map_ne_zero]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) pos).ne'
  obtain ⟨v,pv,n,gp,gm⟩:=obtain_value g q v₀ p₀ ((_root_.map_ne_zero k).mpr pos.ne')
  have da : D (s+P.i (k α))=1 := by rw [d.add,t,f,add_zero]
  have dg : D (s+P.i (k γ))=1 := by rw [d.add,t,f,add_zero]
  obtain ⟨y,ye⟩:=other base m d t f o pos q g.nz eq
  have qa : (-r)^2=normSq s (P.i (k α)) (P.i (k H)) := by rw [neg_sq,q]
  have l:=necessary g d da dg f q v₀ pv n gp eq
  have r₀:=necessary g d da dg f qa v₀ pv.neg (neg_ne_zero.mpr n) gm ye
  exact (map_eq_zero k).mp (RadialPlace.separate
    (sub_ne_zero.mpr (k.injective.ne o)) n gp gm l r₀)
end
end Three.RadialFlip
