import ColumnPath

/-! Infinitesimal column invariance implies invariance under every
real two-by-two substitution. No implicit function assumption is used. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open Polynomial

variable {I : Ideal R} {x y : V ℝ}

lemma path_dvd (u : All I) (a b c d : ℝ) (x y : V ℝ)
    (n : ℕ) (v : ∀ f∈I, X^n∣pencil a b c d x y f) :
    ∀ f∈I, X^n∣Polynomial.derivative (pencil a b c d x y f) := by
  let π := pencil a b c d x y
  obtain ⟨D,k,k₁,k₂,kx,ky⟩ := u.xx
  obtain ⟨E,j,j₁,j₂,jx,jy⟩ := u.xy
  obtain ⟨F,m,m₁,m₂,mx,my⟩ := u.yx
  obtain ⟨G,l,l₁,l₂,lx,ly⟩ := u.yy
  have tr {T : R → R} (t : Law T) : Rule π (fun f => π (T f)) := t.post π
  have r := (((tr k).scale (diag1 a b c d)).plus ((tr j).scale (C b))).plus
    (((tr m).scale (C c)).plus ((tr l).scale (diag2 a b c d)))
  have s := (law_derivative.pre π).scale (disc a b c d)
  have w := rule_eq s r
    (fun z => by simp only [π,Function.comp_apply,p_c,derivative_C,k₁,j₁,m₁,l₁,
       map_zero,mul_zero,add_zero])
    (fun i => by simp only [π,Function.comp_apply,kx,jx,mx,lx,map_zero,map_one,zero_mul,
       one_mul,zero_add,add_zero,mul_zero];exact path_x a b c d x y i)
    (fun i => by simp only [π,Function.comp_apply,ky,jy,my,ly,map_zero,map_one,zero_mul,
       one_mul,zero_add,add_zero,mul_zero];exact path_y a b c d x y i)
  intro f g
  apply prime_X.pow_dvd_of_dvd_mul_left n (a:=disc a b c d)
  · simp [X_dvd_iff,coeff_zero_eq_eval_zero,disc]
  rw [show disc a b c d*Polynomial.derivative (pencil a b c d x y f)=_ from w f]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (v _ (k₂ _ g)) _)
    (dvd_mul_of_dvd_right (v _ (j₂ _ g)) _))
    (dvd_add (dvd_mul_of_dvd_right (v _ (m₂ _ g)) _)
      (dvd_mul_of_dvd_right (v _ (l₂ _ g)) _))

theorem path_zero (u : All I) (a b c d : ℝ) (v : ∀ p∈I, MvPolynomial.eval (pack x y) p=0)
    (p) (h : p∈I) : pencil a b c d x y p=0 := by
  have dv (n : ℕ) : ∀ f∈I, X^n∣pencil a b c d x y f := by
    induction n with
    | zero => simp
    | succ n k =>
      intro f g
      apply X_pow_dvd_iff.mpr
      intro i j
      cases i with
      | zero => simpa [coeff_zero_eq_eval_zero,eval_pencil] using v f g
      | succ i =>
        have e := X_pow_dvd_iff.mp (path_dvd u a b c d x y n k f g) i (by omega)
        rw [coeff_derivative] at e
        exact (mul_eq_zero.mp e).resolve_right (by positivity)
  ext i
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp (dv (i+1) p h) i (Nat.lt_succ_self _)

theorem All.closed (u : All I) (v : ∀ p∈I, MvPolynomial.eval (pack x y) p=0)
    (a b c d : ℝ) (p) (h : p∈I) :
    MvPolynomial.eval (pack (a • x + b • y) (c • x + d • y)) p=0 := by
  have k := eval_pencil (a-1) b c (d-1) x y 1 p
  rw [path_zero u _ _ _ _ v p h,eval_zero,one_smul,one_smul,
    sub_smul,one_smul,sub_smul,one_smul] at k
  rw [show x+(a • x-x+b • y)=a • x + b • y by abel,
    show y+(c • x+(d • y-y))=c • x + d • y by abel] at k
  exact k.symm

#print axioms All.closed
end
end Three.RealPhase.Data.Restriction
