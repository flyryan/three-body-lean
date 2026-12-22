import RateInputEnergy

/-! Read any relative Cartesian polynomial at the centered velocity representative. -/
namespace Three.RateInput
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology 
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def coord : Idx ⊕ Idx → Test := Sum.elim rate (fun i=>C (X i))

def cart : CartesianRing →+* Test := eval₂Hom scalar coord

lemma cart_eq (q : Triple) (x : Vars → ℝ) (m : Data) :
    (read q x).comp cart=eval (cartVars (q,m.body (lift x))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,cart,eval₂Hom_C,eval_C]
    exact DFunLike.congr_fun (scalar_eq q x) a
  rintro (i|i)
  · rw [RingHom.comp_apply,cart,eval₂Hom_X',eval_X,
      coord,Sum.elim_inl,rate_read,cartVars,Sum.elim_inl,m.body_pair]
  rw [RingHom.comp_apply,cart,eval₂Hom_X',eval_X,coord,Sum.elim_inr,
    read,eval₂Hom_C,eval_X]
  rfl

end
end Three.RateInput
