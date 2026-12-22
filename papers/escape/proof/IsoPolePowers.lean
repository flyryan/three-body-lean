import IsoPoleChain

/-! A nonconstant Riccati coordinate cannot belong to a finite stable module over polynomials in its reciprocal. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


lemma powers [CharZero E] (d : Law D) {M : Submodule (coeff d w) E} (r : stable D M)
    (k : D c=0) (e : D v=c-v^2) (h : w*v=1) (y : v∈M) :
    ∀ n : ℕ,v^n∈M := by
  have b : (1:E)∈M:=h ▸ (show w*v∈M from
    M.smul_mem (⟨_,here d w⟩ : coeff d w) y)
  intro n
  suffices v^n∈M ∧ v^(n+1)∈M from this.1
  induction n with
  | zero => simpa using And.intro b y
  | succ n ih =>
    have t : (n: E)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have j : D ((n:E)+1)⁻¹=0 := by
      exact (LineFlex.constants d).inv_mem (show (n:E)+1∈LineFlex.constants d from
        (LineFlex.constants d).add_mem (by simp)
          (LineFlex.constants d).one_mem)
    have y₁ : c*v^n∈M:=M.smul_mem (⟨_,fixed d w k⟩ : coeff d w) ih.1
    have y₂ : ((n:E)+1)⁻¹*D (v^(n+1))∈M :=
      M.smul_mem (⟨_,fixed d w j⟩ : coeff d w) (r _ ih.2)
    refine ⟨ih.2,?_⟩
    convert M.sub_mem y₁ y₂ using 1
    rw [powerD d,e,pow_succ,pow_succ]
    field_simp
    ring

theorem unbounded [CharZero E] (d : Law D) (j : D w≠0)
    (k : D c=0) (e : D v=c-v^2) (h : w*v=1) :
    ¬bounded (coeff d w) D v := by
  rintro ⟨M,f,r,y⟩
  have := noetherian d w
  exact no_inverse d j h (all_powers f (here d w) h (powers d r k e h y))

end
end Three.IsoPole
