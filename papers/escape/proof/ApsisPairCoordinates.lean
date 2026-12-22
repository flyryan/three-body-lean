import ApsisPairProduct

/-! A signed variable switches from the physical reading to its conjugate. -/
namespace Three.ApsisPair
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisImage PhaseLift MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {F G C₁ C₂ : Snapshot→ℝ} {L₁ : V ℝ→ℝ}


lemma component {D : Snapshot→V ℝ} (p : Vec D) (i:Fin 3) :
    PhaseLift.Poly (fun r=>D r i) := by
  obtain ⟨q,a⟩:=p
  exact ⟨q i,fun r=>congrFun (a r) i⟩

lemma coord (k : ℝ) (H : V ℝ) (i:Fin 3) : pair m
    (fun r=>ApsisView.read k H r i) (fun r=>ApsisView.read (-k) H r i) := by
  refine ⟨_,_,_,R2_poly,R2_poly.mul (component (PU.cross (Vec.const H)) i),
    (Poly.const k).mul (component PX i),fun r a=>?_⟩
  have l:=LineKepler.radius_ne a
  have c : len (x r.1.pair)≠0:=l
  simp only [ApsisView.read,recorded,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ←radius_sq,LineKepler.radius]
  exact ⟨pow_ne_zero _ c,by field_simp,by field_simp;ring⟩

lemma value (m : Data) (k : ℝ) (H : V ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    pair m (fun r=>eval (ApsisView.read k H r) p)
      (fun r=>eval (ApsisView.read (-k) H r) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact pair.const c
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul,eval_X]; exact a.mul (coord k H i)

end
end Three.ApsisPair
