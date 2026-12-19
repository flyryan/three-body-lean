import Pairs

/-! In characteristic zero a derivative on a subring, taking values
in an ambient field, can be extended to any further element of the
field. Pseudo-division keeps all coefficients in the original ring. -/
namespace Three.Jet
noncomputable section
open Polynomial
variable {F : Type*} [Field F] (J : Jet F)
    {p q r s : F[X]} {x y : F}

lemma pseudo_drop (hp : p≠0) (hr : r≠0) (le : p.natDegree≤r.natDegree)
    (pos : p.natDegree≠0) :
    (C p.leadingCoeff*r - C r.leadingCoeff*X^(r.natDegree-p.natDegree)*p).natDegree
      < r.natDegree := by
  have cp := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  have cr := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hr)
  have z : (X:F[X])^(r.natDegree-p.natDegree)≠0 := pow_ne_zero _ X_ne_zero
  have a := mul_ne_zero cp hr
  have b := mul_ne_zero (mul_ne_zero cr z) hp
  have d : (C p.leadingCoeff * r).natDegree=r.natDegree := by
    rw [natDegree_mul cp hr,natDegree_C,zero_add]
  have e : (C r.leadingCoeff*X^(r.natDegree-p.natDegree)*p).natDegree=r.natDegree := by
    rw [natDegree_mul (mul_ne_zero cr z) hp,natDegree_mul cr z,natDegree_C,natDegree_X_pow]
    omega
  have edge := degree_sub_lt_left (p:=C p.leadingCoeff*r)
    (q:=C r.leadingCoeff*X^(r.natDegree-p.natDegree)*p)
    (by rw [degree_eq_natDegree a,degree_eq_natDegree b,d,e]) a (by
      simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
      ring)
  by_cases h : C p.leadingCoeff*r-C r.leadingCoeff*X^(r.natDegree-p.natDegree)*p=0
  · rw [h,natDegree_zero];omega
  · exact (natDegree_lt_natDegree h edge).trans_eq d

lemma admits_of_minimal (hp : p≠0) (der : J.pairs p q) (root : p.eval x=0)
    (min : ∀ r s, J.pairs r s → r.eval x=0 → r≠0 → p.natDegree ≤ r.natDegree)
    (v : value x y p q=0) : J.Admits x y := by
  have pos : p.natDegree≠0 := by
    intro z
    have h := eq_C_of_natDegree_eq_zero z
    rw [h,eval_C] at root
    exact hp (by rw [h,root,map_zero])
  intro r s h e
  induction deg : r.natDegree using Nat.strong_induction_on generalizing r s with
  | ind k ih =>
    by_cases nr : r=0
    · subst r
      rw [J.pairs_zero_left h]
      simp [value]
    let n := r.natDegree-p.natDegree
    let b := C r.leadingCoeff * X^n
    let b' := C (s.coeff r.natDegree) * X^n + C r.leadingCoeff * 0
    have rb : J.pairs b b' := J.pairs_mul (J.pairs_C (h r.natDegree)) (J.pairs_Xpow n)
    have f := J.pairs_mul (J.pairs_C (der p.natDegree)) h
    have g := J.pairs_mul rb der
    have pair := J.pairs_sub f g
    have z : (C p.leadingCoeff*r - b*p).eval x=0 := by
      rw [eval_sub,eval_mul,eval_mul,e,root,mul_zero,mul_zero,sub_zero]
    have lt : (C p.leadingCoeff*r-b*p).natDegree < k := by
      rw [←deg];exact pseudo_drop hp nr (min _ _ h e nr) pos
    have small := ih _ lt _ _ pair z rfl
    have eval_subtraction (a b c d : F[X]) :
        value x y (a-b) (c-d)=value x y a c-value x y b d := by
      simp only [value,map_sub,eval_sub];ring
    rw [eval_subtraction,value_mul,value_mul,v,e,root,eval_C] at small
    apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
    simp only [mul_zero,add_zero,zero_add,sub_zero,coeff_natDegree] at small
    rw [mul_zero]
    exact small

theorem admits_some [CharZero F] (x : F) : ∃ y, J.Admits x y := by
  classical
  let S (n : ℕ) := ∃ p q : F[X], J.pairs p q ∧ p.eval x=0 ∧ p≠0 ∧ p.natDegree=n
  by_cases some : ∃ n, S n
  · obtain ⟨p,q,h,e,hp,k⟩ := Nat.find_spec some
    have min (r s : F[X]) (a : J.pairs r s) (b : r.eval x=0) (n : r≠0) :
        p.natDegree ≤ r.natDegree := by
      rw [k]
      exact Nat.find_min' some (show S r.natDegree from ⟨r,s,a,b,n,rfl⟩)
    have d : (derivative p).eval x ≠ 0 := by
      intro bad
      have nz : derivative p ≠ 0 := by
        intro dd
        have pr := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp dd)
        rw [pr,eval_C] at e
        exact hp (by rw [pr,e,map_zero])
      exact (not_lt.mpr (min _ _ (J.pairs_diff h) bad nz))
        (natDegree_derivative_lt (fun e => nz (derivative_of_natDegree_zero e)))
    refine ⟨-(q.eval x)/(derivative p).eval x,J.admits_of_minimal hp h e min ?_⟩
    unfold value
    field_simp
    ring
  · refine ⟨0,J.free_admit _ _ ?_⟩
    intro p q h e
    by_contra n
    exact some ⟨_,p,q,h,e,n,rfl⟩

#print axioms admits_some
end
end Three.Jet
