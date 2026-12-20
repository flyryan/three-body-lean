import OvalTransfer

/-! Every polynomial zero at the moving point vanishes for all substitutions on the ellipse. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {Z : E → E} {x y u v a c k : E}


open MvPolynomial
variable {ι : Type} {K : Subring E} {g : ℝ →+* E} {r t : ι → E}

lemma eval_pair (h : ∀ i, Pair K x y u v (r i) (t i))
    (w : Joint K x u (y*y) (v*v)) (s : ∀ b, g b∈K) (f : MvPolynomial ι ℝ) :
    Pair K x y u v (eval₂ g r f) (eval₂ g t f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂_C,eval₂_C];exact scalar (s a)
  | add p z a b => rw [eval₂_add,eval₂_add];exact a.add b
  | mul_X p i a => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X];exact Pair.mul w a (h i)

lemma secondSq (e : a*(x*x)+c*(y*y)=k) (b : c≠0) :
    y*y=k/c-a/c*(x*x) := by
  field_simp
  linear_combination e

structure Ellipse (Z : E → E) (a c k x y u v : E) : Prop where
  fixA : Z a=0
  fixC : Z c=0
  fixK : Z k=0
  active : Z x≠0 ∨ Z y≠0
  atSeed : a*(x*x)+c*(y*y)=k
  atTarget : a*(u*u)+c*(v*v)=k

theorem Ellipse.transfer [LinearOrder E] [IsStrictOrderedRing E]
    (e : Ellipse Z a c k x y u v) (d : Law Z) (l : 0<a) (b : 0<c)
    (s : ∀ h, Z (g h)=0)
    (h : Joint d.ker x u (y*y) (v*v) → ∀ i, Pair d.ker x y u v (r i) (t i))
    (f : MvPolynomial ι ℝ) (p : eval₂ g r f=0) : eval₂ g t f=0 := by
  have i := fixDiv d e.fixK e.fixC
  have j := fixDiv d e.fixA e.fixC
  have n := secondSq e.atSeed b.ne'
  have w : Joint d.ker x u (y*y) (v*v) := by
    rw [n,secondSq e.atTarget b.ne']
    exact remainder i j
  exact Oval.transfer d i j (div_pos l b) n e.active (eval_pair (h w) w s f) p

end
end Three.Oval
