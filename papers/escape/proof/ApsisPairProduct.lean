import ApsisPairBasic

/-! Pairs are stable under products, and their joint zero test is polynomial. -/
namespace Three.ApsisPair
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisImage PhaseLift MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {F G C₁ C₂ : Snapshot→ℝ} {L₁ : V ℝ→ℝ}


lemma pair.mul (p : pair m F G) (q : pair m C₁ C₂) :
    pair m (fun r=>F r*C₁ r) (fun r=>G r*C₂ r) := by
  obtain ⟨d,x,y,a,b,c,u⟩:=p
  obtain ⟨e,z,w,j,l,n,v⟩:=q
  refine ⟨_,_,_,a.mul j,(b.mul l).add (R2_poly.mul (c.mul n)),
    (b.mul n).add (l.mul c),fun r h=>?_⟩
  obtain ⟨dd,i,k⟩:=u r h
  obtain ⟨ee,α,β⟩:=v r h
  refine ⟨mul_ne_zero dd ee,?_,?_⟩
  · change (d r*e r)*(F r*C₁ r)=(x r*z r+R2 r*(y r*w r))-
      LineKepler.radius r*(x r*w r+z r*y r)
    rw [mul_mul_mul_comm,i,α,←radius_sq];ring
  change (d r*e r)*(G r*C₂ r)=(x r*z r+R2 r*(y r*w r))+
    LineKepler.radius r*(x r*w r+z r*y r)
  rw [mul_mul_mul_comm,k,β,←radius_sq];ring

lemma pair.test (p : pair m F G) : ∃ P, PhaseLift.Poly P ∧
    ∀ r,m.Valid r → (P r=0 ↔ F r=0 ∨ G r=0) := by
  obtain ⟨d,x,y,a,b,c,u⟩:=p
  refine ⟨_,b.sq.sub (R2_poly.mul c.sq),fun r h=>?_⟩
  obtain ⟨dd,i,j⟩:=u r h
  have l : x r^2-R2 r*y r^2=(d r*F r)*(d r*G r):=by rw [i,j,←radius_sq];ring
  change x r^2-R2 r*y r^2=0 ↔ _
  rw [l]
  simp only [mul_eq_zero,dd,false_or]

end
end Three.ApsisPair
