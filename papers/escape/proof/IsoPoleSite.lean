import IsoPolePowers

/-! A regular specialization at the algebraic pole, including the three transverse variables. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


lemma triple (d : Law D) (r : regular A D) (u : w∈A) (k : c∈A)
    (y₁ : D y=x) (x₁ : D x= -y) (z₁ : D z=w*(y-c*z)) :
    y∈finitePart d r ∧ x∈finitePart d r ∧ z∈finitePart d r := by
  let s : Set E:={y,x,z}
  let M:=Submodule.span A s
  have Y : y∈M:=Submodule.subset_span (show y∈s by simp [s])
  have X : x∈M:=Submodule.subset_span (show x∈s by simp [s])
  have Z : z∈M:=Submodule.subset_span (show z∈s by simp [s])
  have f : M.FG:=Submodule.fg_span (by simp [s] : s.Finite)
  have i : stable D M:=by
    apply stable_span d r
    intro l j
    simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at j
    rcases j with rfl|rfl|rfl
    · exact y₁.symm ▸ X
    · rw [x₁];exact M.neg_mem Y
    rw [z₁]
    exact M.smul_mem (⟨_,u⟩ : A) (M.sub_mem Y (M.smul_mem (⟨_,k⟩ : A) Z))
  exact ⟨⟨_,f,i,Y⟩,⟨_,f,i,X⟩,⟨_,f,i,Z⟩⟩

lemma regular_w (d : Law D) (k : D c=0)
    (e : D w=1-c*w^2) : regular (coeff d w) D := by
  apply regular_coeff d
  rw [e]
  exact (coeff d w).sub_mem (coeff d w).one_mem
    ((coeff d w).mul_mem (fixed d _ k) ((coeff d w).pow_mem (here d _) _))

lemma location [CharZero E] (d : Law D) (k : D c=0) (e : D w=1-c*w^2)
    (j : D w≠0) (f : D v=c-v^2) (h : w*v=1) :
    let R:=finitePart d (regular_w d k e)
    let W : R:=⟨w,base d (regular_w d k e) (here d w)⟩
    ∃ Q : Ideal R,Q.IsMaximal ∧ W∈Q := by
  intro R W
  have b : Ideal.span ({W} : Set R)≠⊤ := by
    intro g
    obtain ⟨b,q⟩:=isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp g)
    have i : w*b.val=1:=congrArg Subtype.val q
    have n:=mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (i.trans h.symm)
    exact unbounded d j k f h (n ▸ b.property)
  obtain ⟨Q,p,l⟩:=Ideal.exists_le_maximal _ b
  exact ⟨Q,p,l (Ideal.subset_span (Set.mem_singleton _))⟩

end
end Three.IsoPole
