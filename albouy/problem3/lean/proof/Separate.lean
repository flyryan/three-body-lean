import JetTotal
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! If a divisor has dense image under a given family of functions S,
a nonzero multiple J of its equation is transcendental over S. A
derivation killing S can therefore be chosen to detect J. -/

namespace Three
noncomputable section
open Polynomial
variable {B E : Type*} [CommRing B] [Field E]

def Jet.fixed (S : Subring E) : Jet E where
  atPair a b := a ∈ S ∧ b=0
  one := ⟨S.one_mem,rfl⟩
  add := by
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨S.add_mem a b,add_zero _⟩
  neg := by
    rintro _ _ ⟨a,rfl⟩
    exact ⟨S.neg_mem a,neg_zero⟩
  mul := by
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨S.mul_mem a b,by simp⟩
  atZero := fun h => h.2

theorem no_relation (ψ : B →+* E) (inj : Function.Injective ψ) (S : Subring B)
    (f J : B) (hz : J≠0) (dv : f ∣ J)
    (dense : ∀ a∈S, f ∣ a → a=0) (p : E[X])
    (co : ∀ n, p.coeff n ∈ S.map ψ) (eq : p.eval (ψ J)=0) : p=0 := by
  have nonzero : ψ J≠0 := fun z => hz (inj (z.trans (map_zero ψ).symm))
  have eval_range (q : E[X]) (h : ∀ n, q.coeff n ∈ S.map ψ) :
      q.eval (ψ J)∈ψ.range := by
    rw [eval_eq_sum_range]
    apply ψ.range.sum_mem
    intro i _
    obtain ⟨v,_,v'⟩ := h i
    exact ψ.range.mul_mem ⟨v,v'⟩ (ψ.range.pow_mem (show ψ J∈ψ.range from ⟨J,rfl⟩) i)
  induction deg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    have h (n) : p.divX.coeff n∈S.map ψ := by rw [coeff_divX];exact co _
    obtain ⟨z,ze⟩ := eval_range _ h
    obtain ⟨a,as',ae⟩ := co 0
    have w := congrArg (eval (ψ J)) (divX_mul_X_add p)
    rw [eval_add,eval_mul,eval_X,eval_C,eq,←ze,←ae,←map_mul,←map_add] at w
    have e := inj (w.trans (map_zero ψ).symm)
    have ad : f ∣ a := by
      rw [show a= -(z*J) from eq_neg_of_add_eq_zero_right e]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right dv _)
    have a0 := dense _ as' ad
    have c0 : p.coeff 0=0 := ae.symm.trans (by rw [a0,map_zero])
    have d0 : p.divX=0 := by
      by_cases h0 : p.natDegree=0
      · rw [eq_C_of_natDegree_eq_zero h0,divX_C]
      have ll : p.divX.natDegree<k := by rw [natDegree_divX_eq_natDegree_tsub_one];omega
      refine ih _ ll _ h ?_ rfl
      rw [←ze]
      apply (mul_eq_zero.mp _).resolve_right nonzero
      rw [←map_mul,show z*J=0 by simpa [a0] using e,map_zero]
    simpa only [d0,zero_mul,c0,map_zero,add_zero] using (divX_mul_X_add p).symm

theorem separate [CharZero E] (ψ : B →+* E) (inj : Function.Injective ψ) (S : Subring B)
    (f J : B) (hz : J≠0) (dv : f ∣ J)
    (dense : ∀ a∈S, f ∣ a → a=0) :
    ∃ D : E → E, Law D ∧ (∀ a∈S, D (ψ a)=0) ∧ D (ψ J)=1 := by
  let T := Jet.fixed (S.map ψ)
  have h := T.free_admit (ψ J) 1 (fun p _ u e =>
    no_relation ψ inj S f J hz dv dense p (fun i => (u i).1) e)
  obtain ⟨D,d,r⟩ := (T.adj h).total
  exact ⟨D,d,fun a ha => r _ _ (T.extend h ⟨⟨a,ha,rfl⟩,rfl⟩),r _ _ (T.root_pair h)⟩

#print axioms separate
end
end Three
