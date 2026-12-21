module

public import LineBasis.Rates

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam


open LineGuard Finset
variable {m X : Label → ℝ}

/-- A nonconstant quotient of the force operator can only carry a
strictly negative eigenvalue. Work with all four labels before projection. -/
lemma damping {F : (Label→ℝ) →ₗ[ℝ] ℝ} {k : ℝ}
    (p : ∀ i,0<m i) (s : StrictMono X) (zero : ∀ c : ℝ,F (fun _=>c)=0)
    (nz : ∃ y,F y≠0)
    (e : ∀ y, F (gravity m X y)= -k * F y) : 0<k := by
  let b (i j : Label) : ℝ := if i=j then 1 else 0
  let a (i : Label):=F (b i)/m i
  have eval (y : Label→ℝ) : F y=∑i, m i*a i*y i := by
    conv => lhs; arg 2; rw [show y=∑i,y i • b i by
      funext j
      simp [b,Finset.sum_apply]]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    unfold a
    have r:=(p i).ne'
    field_simp
  have diff : ∃ i j,a i≠a j := by
    by_contra! h
    obtain ⟨v,u⟩:=nz
    have l : F a=0:=(congrArg F (funext fun i=>h i 0)).trans (zero (a 0))
    rw [eval] at l
    have non (i : Label) : 0≤m i*a i*a i:=by
      rw [mul_assoc,←sq]
      exact mul_nonneg (p i).le (sq_nonneg _)
    have b₀ (i : Label) : a i=0:=by
      have r:=(sum_eq_zero_iff_of_nonneg (fun j _=>non j)).mp l i (mem_univ _)
      have w:=(p i).ne'
      simpa [w] using r
    apply u
    simp [eval v,b₀]
  have z:=dissipation p s a diff
  rw [←eval] at z
  have g : gravity m X a=accel m (baseEdges X) a -
      (fun _=>accel m (baseEdges X) a 0):=rfl
  have r:=e a
  rw [g,map_sub,zero,sub_zero] at r
  rw [r] at z
  have d : 0≤F a:=by
    rw [eval]
    apply sum_nonneg
    intro i _
    rw [mul_assoc,←sq]
    exact mul_nonneg (p i).le (sq_nonneg _)
  by_contra! c
  exact z.not_ge (mul_nonneg (neg_nonneg.mpr c) d)

end LineBasis
