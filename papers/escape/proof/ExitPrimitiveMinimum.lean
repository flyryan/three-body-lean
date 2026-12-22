import ExitPrimitiveGradient

/-! A proper family closed under all formal partial derivatives vanishes. -/
namespace Three.ExitPrimitive
noncomputable section
open MvPolynomial ExitRate ExitRows ExitLift
variable {E ι : Type} [Field E] [Fintype ι] {s : E} {D W : E → E} {k : ℝ →+* E}
  {f : ι → E} {φ : MvPolynomial ι ℝ →+* E}


omit [Fintype ι] in
lemma constant_iff {f : (MvPolynomial ι ℝ)} (h : ∀ i,pderiv i f=0) : f=C (f.coeff 0) := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m=0
  · simp [hm]
  obtain ⟨i,ne⟩: ∃ i,m i ≠0 := by
    by_contra! p
    exact hm (Finsupp.ext p)
  let d:=m-Finsupp.single i 1
  have e : d+Finsupp.single i 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have a:=congrArg (fun q : (MvPolynomial ι ℝ)=>q.coeff d) (h i)
  simp only [coeff_pderiv,e] at a
  have nz : (d i:ℝ)+1≠0:=by positivity
  have b:=(mul_eq_zero.mp (show f.coeff m*((d i:ℝ)+1)=0 by simpa using a)).resolve_right nz
  simpa [coeff_C,hm,Ne.symm hm] using b

omit [Fintype ι] in
theorem trivial (F : (MvPolynomial ι ℝ)→Prop) (c : ∀ r,F (C r) → r = 0)
    (d : ∀ p,F p → ∀ i,F (pderiv i p)) (p : (MvPolynomial ι ℝ)) (g : F p) : p=0 := by
  by_contra ne
  let R (n : ℕ):=∃ f : (MvPolynomial ι ℝ),f≠0 ∧ F f ∧ f.totalDegree=n
  have any : ∃ n,R n:=⟨_,p,ne,g,rfl⟩
  classical
  obtain ⟨f,b,u,e⟩:=Nat.find_spec any
  have q (i) : pderiv i f=0 := by
    by_contra m
    have k:=Nat.find_min' any (show R (pderiv i f).totalDegree from ⟨_,m,d _ u _,rfl⟩)
    have a:=deg_pderiv i f
    have j : f.totalDegree=0:=by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp j,pderiv_C] at m
    exact m rfl
  have w:=constant_iff q
  rw [w] at u
  exact b (w.trans (by rw [c _ u,map_zero]))


end
end Three.ExitPrimitive
