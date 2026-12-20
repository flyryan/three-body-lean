import IndependentIntegral

/-! Homogeneous components on a quadratic cone.  The product surface
has one more high-degree factor at nonzero energy.  It enters the
leading and subleading equations through the same multiplier. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K] {i : ℕ} {a : Poly K}

lemma piece_mul (h : Hom i a) (p : Poly K) (n : ℕ) :
    HC (i+n) (a*p)=a*HC n p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    unfold HC at *
    rw [mul_add,map_add,map_add,mul_add,hp,hq]
  | monomial m b =>
    have u : Hom m.degree (monomial m b) := isHomogeneous_monomial _ rfl
    rw [hc_hom (h.mul u),hc_hom u]
    by_cases e : n=m.degree <;> simp [e]

lemma piece_dvd (h : Hom i a) {p : Poly K} (d : a∣p) (n : ℕ) :
    a∣HC n p := by
  obtain ⟨q,rfl⟩ := d
  by_cases e : i≤n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [piece_mul h];exact dvd_mul_right _ _
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add,HC,map_add]
    exact dvd_add hp hq
  | monomial m b =>
    have u : Hom m.degree (monomial m b) := isHomogeneous_monomial _ rfl
    rw [hc_hom (h.mul u),ite_eq_right (by omega)]
    exact dvd_zero _

lemma piece_const (x : K) (p : Poly K) (n : ℕ) :
    HC n (C x*p)=C x*HC n p := by
  simpa only [zero_add] using piece_mul
    (show Hom 0 (C x : Poly K) from isHomogeneous_C _ _) p n

namespace RegularPair
variable {E : Type} [Field E] {T S : Poly E} (u : RegularPair T S)
include u

lemma surface_degree (g c : E) :
    (surface T S g c).totalDegree=2+(divisorForm S c).totalDegree := by
  have k := head_sub_C (show 0<T.totalDegree by rw [hom_deg u.kinetic u.t_nz];decide) g
  have e := k.1.trans (hom_deg u.kinetic u.t_nz)
  have l : divisorForm S c≠0 := by
    unfold divisorForm
    split
    · exact one_ne_zero
    · exact u.prime.ne_zero
  have r := totalDegree_mul_of_isDomain (u.prime_t g).ne_zero l
  rw [e] at r
  exact (head_sub_C (show 0<((T-C g)*divisorForm S c).totalDegree by omega) c).1.trans r

lemma flow_remainder {g c : E} {r : Poly E} {n : ℕ}
    (v : surface T S g c*r≠0) (d : (surface T S g c*r).totalDegree≤n+1) :
    0<n ∧ ∃ b w : Poly E, surface T S g c*r=T*b-C g*b-w ∧
      b.totalDegree<n ∧ (w=0 ∨ w.totalDegree+1<n) := by
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul v) (right_ne_zero_of_mul v),
    u.surface_degree] at d
  refine ⟨by omega,divisorForm S c*r,C c*r,?_,(totalDegree_mul _ _).trans_lt (by omega),?_⟩
  · rw [surface];ring
  by_cases z : c=0
  · left;rw [z,map_zero,zero_mul]
  right
  rw [divisorForm,ite_eq_right z,hom_deg u.angular u.prime.ne_zero] at d
  have k := totalDegree_mul (C c) r
  rw [totalDegree_C] at k
  omega
end RegularPair

end
end Three
