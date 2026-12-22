import ExitForceSign

/-! Projecting a second primitive onto one radical in a finite splitting field. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


variable [FiniteDimensional R E] [IsGalois R E]

theorem isolate (base : Base R j) (m : Param i s j)
    (l : Law D) (d₀ : D s=1) (f₀ : ∀ k,D (i k)=0)
    (k₁ : SplitPair a b c d) (k₂ : SplitPair a b e f)
    (q : r^2=normSq s (i a) (i b)) (g₁ : x^2=normSq s (i c) (i d))
    (g₂ : y^2=normSq s (i e) (i f)) (n₁ : x≠0) (n₂ : y≠0)
    (z₁ : u∈j.fieldRange) (z₂ : v∈j.fieldRange)
    (p : admits D r (axis s (i g) (i h)+(r/x)^3*u+(r/y)^3*v)) :
    admits D r (4*axis s (i g) (i h)) := by
  refine opposed l (commute base m l d₀ f₀) (fun σ=>base.fixed σ ?_)
    (fun σ=>base.fixed σ (axis_mem m g h)) (swap base m k₁ q g₁ n₁ z₁)
    (swap base m k₂ q g₂ n₂ z₂) (possible base m q g₂ z₂) p
  rw [q]
  exact basic m a b

def term (s r g h : E) := (g*s+h)/r^3

omit [CharZero E] in
lemma connect (l : Law D) (d₀ : D s=1) (n : r≠0) (g h a b c d : E)
    (p : D (D z)=term s r g h + term s x a b + term s y c d) :
    admits D r (axis s g h+(r/x)^3*axis s a b+(r/y)^3*axis s c d) := by
  refine ⟨s*D z-z,?_⟩
  rw [l.sub,prodD l,d₀,one_mul,p]
  unfold term axis
  rw [div_pow,div_pow]
  have k : r^3*((g*s+h)/r^3) = g*s+h := mul_div_cancel₀ _ (pow_ne_zero _ n)
  simp only [div_eq_mul_inv] at k ⊢
  linear_combination s*k

end
end Three.ExitForce
