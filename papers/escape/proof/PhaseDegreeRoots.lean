import PhaseDegreeAffine

/-! Each energy gives two distinct roots on the same affine line. -/
namespace Three.PhaseDegree
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {ι : Type} {f : ℝ→ι→ℝ} {P : MvPolynomial ι ℝ} {L : Finset ℝ}


open Polynomial

def signed (a : ℝ) (j : Bool) := if j then Real.sqrt a else -Real.sqrt a

lemma sq {a : ℝ} (p : 0<a) (j : Bool) : (signed a j)^2=a := by
  cases j <;> simp [signed, Real.sq_sqrt p.le]

lemma inject {g : ℝ→ℝ} (p : ∀ k∈L, 0<g k) (d : Function.Injective g) :
    Function.Injective (fun z : L × Bool=>signed (g z.1) z.2) := by
  rintro ⟨⟨k,i⟩,a⟩ ⟨⟨r,j⟩,b⟩ f
  change signed (g k) a=signed (g r) b at f
  have e:k=r:=d ((sq (p k i) a).symm.trans ((congrArg (·^2) f).trans (sq (p r j) b)))
  subst r
  have y : 0<Real.sqrt (g k):=Real.sqrt_pos.mpr (p k i)
  have z:a=b:=by
    cases a <;> cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at f ⊢ <;>
      (exfalso; linarith)
  subst b
  rfl

theorem interpolate {g : ℝ→ℝ} (a : Affine f) (p : ∀ k∈L,0<g k) (d : Function.Injective g)
    (e : ∀ k∈L, ∀ s:ℝ, s^2=g k → MvPolynomial.eval (f s) P=0)
    (n : P.totalDegree<L.card*2) (s : ℝ) : MvPolynomial.eval (f s) P=0 := by
  obtain ⟨q,t,u⟩:=restrict P a
  have v:q=0:=by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero q (inject p d)
    · intro i
      rw [←u]
      exact e _ i.1.property _ (sq (p _ i.1.property) i.2)
    simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using t.trans_lt n
  rw [u,v,eval_zero]

end
end Three.PhaseDegree
