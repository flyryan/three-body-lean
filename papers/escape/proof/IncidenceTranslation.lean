import SpanSpaceFinal

/-! Translate the second column from the origin, holding the first fixed. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


open Polynomial

def delta (z : V ℝ) := derivVec (pack (0 : V R) (MvPolynomial.C ∘ z))

lemma rule (z : V ℝ) : Law (delta z) := deriv_law _

lemma fixed (z : V ℝ) (t : ℝ) : delta z (MvPolynomial.C t)=0 := derivVec_C _ _

lemma left (z : V ℝ) (j) : delta z (Xd j)=0 := derivVec_X (pack (0 : V R) (MvPolynomial.C ∘ z)) (.inl j)

lemma right (z : V ℝ) (j) : delta z (Yd j)=MvPolynomial.C (z j) := derivVec_X (pack (0 : V R) (MvPolynomial.C ∘ z)) (.inr j)

def path (z : V ℝ) : R →+* ℝ[X] :=
  MvPolynomial.eval₂Hom C (pack (0:V ℝ[X]) (fun i => X*C (z i)))

lemma step (z : V ℝ) (f : R) : derivative (path z f)=path z (delta z f) := by
  have c (t : ℝ) : path z (MvPolynomial.C t)=C t := MvPolynomial.eval₂Hom_C _ _ _
  have x (i) : path z (Xd i)=0 := MvPolynomial.eval₂Hom_X' C (pack (0:V ℝ[X]) (fun i => X*C (z i))) (.inl i)
  have y (i) : path z (Yd i)=X*C (z i) := MvPolynomial.eval₂Hom_X' C (pack (0:V ℝ[X]) (fun i => X*C (z i))) (.inr i)
  refine rule_eq (law_derivative.pre (path z)) ((rule z).post (path z)) ?_ ?_ ?_ f
  all_goals simp only [Function.comp_apply]
  · intro t
    rw [c,derivative_C,fixed,map_zero]
  · intro i
    rw [x,map_zero,left,map_zero]
  intro i
  rw [y,derivative_mul,derivative_X,derivative_C,mul_zero,one_mul,add_zero,right,c]

lemma value (z : V ℝ) (t : ℝ) (f : R) :
    (path z f).eval t=MvPolynomial.eval (pack 0 (t • z)) f := by
  have a : (evalRingHom t).comp (path z)=MvPolynomial.eval (pack 0 (t • z)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,path,MvPolynomial.eval₂Hom_C,coe_evalRingHom,eval_C,MvPolynomial.eval_C]
    intro i
    rw [RingHom.comp_apply,path,MvPolynomial.eval₂Hom_X',coe_evalRingHom,MvPolynomial.eval_X]
    cases i <;> simp [pack]
    exact mul_comm _ _
  exact DFunLike.congr_fun a _

end
end Three.Incidence
