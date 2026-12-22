import ApsisFloodFinal

/-! Represent a pair of conjugate observations with one common polynomial denominator. -/
namespace Three.ApsisPair
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisImage PhaseLift MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {F G C₁ C₂ : Snapshot→ℝ} {L₁ : V ℝ→ℝ}


def R2 (r : Snapshot) := (x r.1.pair) ⋆₃ (x r.1.pair)

lemma R2_poly : PhaseLift.Poly R2 := ApsisView.PX.dot ApsisView.PX

lemma radius_sq (r : Snapshot) : (LineKepler.radius r)^2=R2 r :=
  Real.sq_sqrt (RealPhase.sq_nonneg _)

def pair (m : Data) (F G : Snapshot→ℝ) :=
  ∃ D P Q,PhaseLift.Poly D ∧ PhaseLift.Poly P ∧ PhaseLift.Poly Q ∧ ∀ r,m.Valid r→
    D r≠0 ∧ D r*F r=P r-LineKepler.radius r*Q r ∧ D r*G r=P r+LineKepler.radius r*Q r

lemma pair.const (c : ℝ) : pair m (fun _=>c) (fun _=>c) :=
  ⟨_,_,_,.const 1,.const c,.const 0,fun _ _=>by simp⟩

lemma pair.add (p : pair m F G) (q : pair m C₁ C₂) :
    pair m (fun r=>F r+C₁ r) (fun r=>G r+C₂ r) := by
  obtain ⟨d,x,y,a,b,c,u⟩:=p
  obtain ⟨e,z,w,j,l,n,v⟩:=q
  refine ⟨_,_,_,a.mul j,(j.mul b).add (a.mul l),(j.mul c).add (a.mul n),fun r h=>?_⟩
  obtain ⟨dd,i,k⟩:=u r h
  obtain ⟨ee,α,β⟩:=v r h
  refine ⟨mul_ne_zero dd ee,?_,?_⟩
  · linear_combination e r*i + d r*α
  linear_combination e r*k + d r*β

end
end Three.ApsisPair
