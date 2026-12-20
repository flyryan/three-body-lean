import LinePolynomialBase

/-! Remove a denominator using just one place above each finite point. -/
namespace Three.LinePolynomial
noncomputable section
open Polynomial LineValue LineChart LineBranch
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {s x : E}
  {i : K →+* E} {j : FieldOf K →+* E} {p : K[X]}


theorem Param.polynomial [IsAlgClosed K] (m : Param i s j) (r : x∈j.fieldRange)
    (h : FiniteAt i s x) : ∃ p : K[X], x=polyMap j p := by
  obtain ⟨p,q,n,e,t⟩ := cover j r
  have d : q.degree=0 := by
    by_contra w
    obtain ⟨a,k⟩ := IsAlgClosed.exists_root q w
    obtain ⟨P,rfl,v,f⟩ := h a
    have l := m.value v q
    rw [show q.eval a=0 from k] at l
    have u := LineTame.small_product l f
    rw [t] at u
    have y : p.IsRoot a := (m.value v p).unique u
    exact not_isUnit_X_sub_C a (e (dvd_iff_isRoot.mpr y) (dvd_iff_isRoot.mpr k))
  have g := eq_C_of_degree_eq_zero d
  let b := q.coeff 0
  have l : b≠0 := fun k => n (g.trans (by rw [show q.coeff 0=0 from k,map_zero]))
  have y := (map_ne_zero_iff _ i.injective).mpr l
  have u : i b*x=polyMap j p := by
    have f : polyMap j q=i b := (congrArg (polyMap j) g).trans (m.const b)
    rw [←f,t]
  exact ⟨C b⁻¹*p,by rw [map_mul,m.const,map_inv₀,←u,inv_mul_cancel_left₀ y]⟩

end
end Three.LinePolynomial
