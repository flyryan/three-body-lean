import LockField

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Transfer an identity on a late real ray to the abstract field.
The signed radical may be negative on the full ray. -/

open Filter Topology ExitGerm

variable {h p q U V A W C Z m n : ℝ}

lemma evaluation (s r : ℝ → ℝ) (h p q U V A W C Z : ℝ) :
    body (put s) (put r) (k h) (k p) (k q) (k U) (k V) (k A) (k W) (k C) (k Z)
    = put (fun t => body (s t) (r t) h p q U V A W C Z) := by
  simp only [body,same,dual,axis,east,north,leaf,part,mix,grid,
    div_eq_mul_inv,pow_succ,pow_zero]
  rfl

theorem lock {f s r : ℝ → ℝ} (prim : OpenTest.primitive f) (mn : m≠0)
    (d : ∀ᶠ t in atTop, s t=(t+n)/m)
    (rr : ∀ᶠ t in atTop, r t ^ 2=s t ^ 2+1)
    (fh : h≠0) (fu : U≠0) (fv : V≠0) (fw : W≠0) (fc : C≠0)
    (e : ∀ᶠ t in atTop,m * f t=body (s t) (r t) h p q U V A W C Z) :
    p=0 ∧ q=0 := by
  obtain ⟨y,j,g,w,u⟩:=prim
  obtain ⟨T,b,δ⟩:=ExitGerm.extend
  refine lift (p:=p) (q:=q) (A:=A) (Z:=Z) (n:=n) (s:=put s) (r:=put r)
    b (OpenEmbed.germ w u) mn ?_ ?_ fh fu fv fw fc ?_
  · rw [div_eq_mul_inv];exact equals (f:=s) (g:=fun t=>(t+n)*m⁻¹)
      (by simpa only [div_eq_mul_inv] using d)
  · simp only [sq]
    exact equals (f:=fun t=>r t*r t) (g:=fun t=>s t*s t+1) (by simpa only [sq] using rr)
  · rw [δ (show ExitGerm.along y f from j),evaluation]
    exact equals (f:=fun t=>m*f t) e

end
end Three.Locked
