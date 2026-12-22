import Dynamics

/-! A differential ideal over a characteristic zero field has stable
minimal primes. The proof uses prime avoidance and differentiation of
a single multiple of a power. No Noetherian or smoothness hypothesis. -/
namespace Three
noncomputable section

section Comm
variable {A : Type*} [CommRing A] {I J : Ideal A}

lemma multiple_power (k : I∈J.minimalPrimes) {x : A} (h : x∈I) :
    ∃ n : ℕ, ∃ r∉I, r*x^n∈J := by
  have p : I.IsPrime := k.1.1
  let S : Submonoid A :=
    { carrier := {y | ∃ n : ℕ, ∃ r∉I, r*x^n=y}
      one_mem' := ⟨0,1,p.one_notMem,by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i,r,a,rfl⟩ ⟨j,s,b,rfl⟩
        exact ⟨i+j,r*s,p.mul_notMem a b,by rw [pow_add,mul_mul_mul_comm]⟩ }
  by_contra bad
  have no : Disjoint (J : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ u ⟨n,r,e,rfl⟩
    exact bad ⟨n,r,e,u⟩
  obtain ⟨P,pr,le,dis⟩ := Ideal.exists_le_prime_disjoint J S no
  have sub : P≤I := by
    intro a ha
    by_contra out
    exact Set.disjoint_left.mp dis ha ⟨0,a,out,by simp⟩
  have hx : x∈P := k.2 (show P.IsPrime ∧ J≤P from ⟨pr,le⟩) sub h
  exact Set.disjoint_left.mp dis hx ⟨1,1,p.one_notMem,by simp⟩

theorem stable_prime {F : Type*} [Field F] [CharZero F] (c : F →+* A)
    {D : A → A} (d : Law D) (s : ∀ t∈J, D t∈J)
    (k : I∈J.minimalPrimes) : ∀ t∈I, D t∈I := by
  intro x h
  have p : I.IsPrime := k.1.1
  have co (n : ℕ) : (n+1:A)∉I := by
    intro b
    have nn : (n+1:F)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : c ((n+1:F)⁻¹)*(n+1:A)=1 := by
      rw [←show c (n+1:F)=n+1 by rw [map_add,map_natCast,map_one],
        ←map_mul,inv_mul_cancel₀ nn,map_one]
    exact p.one_notMem (e ▸ I.mul_mem_left _ b)
  by_contra out
  obtain ⟨n,r,a,b⟩ := multiple_power k h
  induction n generalizing r with
  | zero => rw [pow_zero,mul_one] at b;exact a (k.1.2 b)
  | succ n ih =>
    apply ih (r:=r*r*(n+1)*D x) (p.mul_notMem (p.mul_notMem (p.mul_notMem a a) (co n)) out)
    have t := J.sub_mem (J.mul_mem_left r (s _ b)) (J.mul_mem_left (D r) b)
    rw [prodD d,powerD d,show r*(D r*x^(n+1)+r*((n+1:A)*x^n*D x))-D r*(r*x^(n+1))
      = r*r*(n+1)*D x*x^n by ring] at t
    exact t
end Comm

namespace RealPhase.Data
open MvPolynomial
variable (m : Data)

lemma stable_span (F) : m.Invariant (Ideal.span {m.relation F}) := by
  intro x h
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp h
  rw [prodD m.law,m.constant_relation,zero_mul,zero_add]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

lemma stable_component {I : Ideal Phase} {F}
    (h : I∈(Ideal.span {m.relation F}).minimalPrimes) : m.Invariant I :=
  stable_prime (m.relation.comp C) m.law (m.stable_span F) h

theorem hypersurface {I : Ideal Phase} (d : Divisor I) :
    m.Invariant I ↔ ∃ F : InvariantPolynomial ℝ, F≠0 ∧ m.relation F≠0 ∧
      I∈(Ideal.span {m.relation F}).minimalPrimes := by
  constructor
  · intro h
    obtain ⟨F,nf,n,_,k⟩ := m.consequence d h
    exact ⟨F,nf,n,k⟩
  · rintro ⟨_,_,_,k⟩
    exact m.stable_component k

#print axioms hypersurface
end RealPhase.Data
end
end Three
