import Length
/-! Elementary vector algebra. No definiteness is used here.
We work over the fraction field of the polynomial algebra. -/
namespace Three
noncomputable section
section comm
variable {A : Type*} [CommRing A]

lemma cycle_dot (a b c : V A) : (a ×₃ b) ⋆₃ c=(b ×₃ c) ⋆₃ a := by simp [cross,dot3];ring
lemma dot_cycle (a b c : V A) : a ⋆₃ (b ×₃ c)=(a ×₃ b) ⋆₃ c := by simp [cross,dot3];ring
lemma cross_self (a : V A) : a ×₃ a=0 := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma cross_flip (a b : V A) : a ×₃ b= -(b ×₃ a) := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma cross_zero (a : V A) : a ×₃ 0=0 := by funext i;fin_cases i <;> simp [cross]
lemma zero_cross (a : V A) : 0 ×₃ a=0 := by rw [cross_flip,cross_zero,neg_zero]
lemma cross_sum (a b c : V A) : a ×₃ (b+c)=a ×₃ b+a ×₃ c := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma sum_cross (a b c : V A) : (a+b) ×₃ c=a ×₃ c+b ×₃ c := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma cross_diff (a b c : V A) : a ×₃ (b-c)=a ×₃ b-a ×₃ c := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma cross_scaled (k : A) (a b : V A) : a ×₃ (k • b)=k • (a ×₃ b) := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma scaled_cross (k : A) (a b : V A) : (k • a) ×₃ b=k • (a ×₃ b) := by
  funext i;fin_cases i <;> simp [cross] <;> ring
lemma double_cross (a b c : V A) :
    a ×₃ (b ×₃ c)=(a ⋆₃ c) • b-(a ⋆₃ b) • c := by
  funext i;fin_cases i <;> simp [cross,dot3] <;> ring
lemma cross_double (a b c : V A) :
    (a ×₃ b) ×₃ c=(c ⋆₃ a) • b-(c ⋆₃ b) • a := by
  rw [cross_flip,double_cross,neg_sub]
lemma spatial_basis (a b c m : V A) :
    ((a ×₃ b) ⋆₃ c) • m=
    (a ⋆₃ m) • (b ×₃ c)+(b ⋆₃ m) • (c ×₃ a)+(c ⋆₃ m) • (a ×₃ b) := by
  funext i;fin_cases i <;> simp [cross,dot3] <;> ring
end comm

variable {F : Type*} [Field F] {a b c u w m : V F}

lemma perp_zero (h : (a ×₃ b) ⋆₃ c≠0) (p : a ⋆₃ m=0) (q : b ⋆₃ m=0)
    (r : c ⋆₃ m=0) : m=0 := by
  have t := spatial_basis a b c m
  rw [p,q,r,zero_smul,zero_smul,zero_smul,zero_add,zero_add] at t
  exact (smul_eq_zero.mp t).resolve_left h

lemma perp_both (h : det2 u w≠0) (p : u ⋆₃ m=0) (q : w ⋆₃ m=0) :
    ∃ t : F, m=t • (u ×₃ w) := by
  let n := u ×₃ w
  have hn : n ⋆₃ n≠0 := by
    unfold n
    rw [cross_sq]
    exact h
  have z : n ×₃ m=0 := by rw [show n=u ×₃ w from rfl,cross_double,dot_comm m,
    dot_comm m,p,q,zero_smul,zero_smul,sub_zero]
  have e := double_cross n n m
  rw [z,cross_zero] at e
  refine ⟨(n ⋆₃ n)⁻¹*(n ⋆₃ m),?_⟩
  rw [mul_smul,←show (n ⋆₃ n) • m=(n ⋆₃ m) • n from (sub_eq_zero.mp e.symm).symm]
  exact (inv_smul_smul₀ hn m).symm

lemma angular_covector {p q : V F}
    (nu : u ⋆₃ u≠0) (h : det2 u w≠0) (a : u ⋆₃ p=0) (b : w ⋆₃ q=0)
    (s : w ⋆₃ p+u ⋆₃ q=0) :
    ∃ Λ : V F, p=u ×₃ Λ ∧ q=w ×₃ Λ := by
  let t := (u ⋆₃ u)⁻¹ • (p ×₃ u)
  have ut : u ×₃ t = p := by
    rw [show t=(u ⋆₃ u)⁻¹ • (p ×₃ u) from rfl,cross_scaled,double_cross,a,zero_smul,sub_zero,inv_smul_smul₀ nu]
  have i : u ⋆₃ (q-w ×₃ t)=0 := by
    rw [dot_sub,dot_cycle,cross_flip]
    rw [←ut,dot_cycle] at s
    simp only [dot3,Pi.neg_apply] at s ⊢
    linear_combination s
  have j : w ⋆₃ (q-w ×₃ t)=0 := by
    rw [dot_sub,b,dot_comm w,cross_dot_l,sub_zero]
  obtain ⟨k,eq⟩ := perp_both h i j
  refine ⟨t-k • u,by rw [cross_diff,cross_scaled k,cross_self,smul_zero,sub_zero,ut],?_⟩
  rw [cross_diff,cross_scaled k,cross_flip w u,smul_neg,sub_neg_eq_add,←eq,add_comm,sub_add_cancel]

#print axioms angular_covector
end
end Three
