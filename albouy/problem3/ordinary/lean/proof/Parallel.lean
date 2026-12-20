import Exterior

/-! The scalar relation shared by the three velocity variations. -/
namespace Three
noncomputable section
variable {F : Type*} [Field F] {x u w A Λ : V F}

lemma projected (u : V F) :
    u ⋆₃ A - x ⋆₃ (u ×₃ Λ)=u ⋆₃ (A-Λ ×₃ x) := by
  rw [dot_sub,dot_cycle u Λ x,dot_comm x]

theorem parallel (nt : (u ×₃ w) ⋆₃ x≠0) (n : u ⋆₃ u≠0)
    (p : (u ⋆₃ u)*(x ⋆₃ A)=(x ⋆₃ u)*(u ⋆₃ A-x ⋆₃ (u ×₃ Λ)))
    (q : (u ⋆₃ u)*(w ⋆₃ A-x ⋆₃ (w ×₃ Λ))=
      (u ⋆₃ w)*(u ⋆₃ A-x ⋆₃ (u ×₃ Λ))) :
    ∃ k : F, A=Λ ×₃ x+k • u := by
  rw [projected] at p
  rw [projected,projected] at q
  let m := A-Λ ×₃ x
  let k := (u ⋆₃ m)/(u ⋆₃ u)
  have e : k*(u ⋆₃ u)=u ⋆₃ m := div_mul_cancel₀ _ n
  have b : u ⋆₃ (m-k • u)=0 := by rw [dot_sub,dot_mul,e,sub_self]
  have c : w ⋆₃ (m-k • u)=0 := by
    rw [dot_sub,dot_mul,dot_comm w u]
    apply mul_left_cancel₀ n
    change (u ⋆₃ u)*(w ⋆₃ m)=(u ⋆₃ w)*(u ⋆₃ m) at q
    linear_combination q-(u ⋆₃ w)*e
  have d : x ⋆₃ (m-k • u)=0 := by
    have xx : x ⋆₃ m=x ⋆₃ A := by
      rw [show m=A-Λ ×₃ x from rfl,dot_sub,dot_comm x (Λ ×₃ x),cross_dot_r,sub_zero]
    rw [dot_sub,dot_mul,xx]
    apply mul_left_cancel₀ n
    change (u ⋆₃ u)*(x ⋆₃ A)=(x ⋆₃ u)*(u ⋆₃ m) at p
    linear_combination p-(x ⋆₃ u)*e
  have t : A-Λ ×₃ x=k • u := sub_eq_zero.mp (perp_zero nt b c d)
  exact ⟨k,(sub_eq_iff_eq_add.mp t).trans (add_comm _ _)⟩

lemma parallel_sum {x y a b : V F} {r s t : F}
    (h : det2 u w≠0)
    (p : a=Λ ×₃ x + r • u) (q : b=Λ ×₃ y+s • w)
    (z : a+b=Λ ×₃ (x+y)+t • (u+w)) :
    r=t ∧ s=t := by
  rw [p,q,cross_sum,smul_add,add_add_add_comm] at z
  have v := add_left_cancel z
  have nz : u ×₃ w≠0 := by
    intro e
    have g := cross_sq u w
    rw [e,zero_dot] at g
    exact h g.symm
  have a₁ := congrArg (fun v => v ×₃ w) v
  have a₂ := congrArg (fun v => u ×₃ v) v
  simp only [sum_cross,scaled_cross,cross_self,smul_zero,add_zero] at a₁
  simp only [cross_sum,cross_scaled,cross_self,smul_zero,zero_add] at a₂
  have eq {a b : F} (ab : a • (u ×₃ w)=b • (u ×₃ w)) : a=b := by
    have t : (a-b) • (u ×₃ w)=0 := by rw [sub_smul,ab,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_right nz)
  exact ⟨eq a₁,eq a₂⟩

#print axioms parallel_sum
end
end Three
