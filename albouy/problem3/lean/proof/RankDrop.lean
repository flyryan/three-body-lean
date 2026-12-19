import RankMotion

/-! Strict prime inclusions detected by momentum changes. The estimates
are valid over arbitrary residue fields and at singular points. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial
variable {P : Ideal Phase} {n : ℕ∞}

lemma drop_one {D : Phase → Phase} (d : Law D) (p : P.IsPrime) (t : P.height≤n+1)
    {x} (a : x∈P) (b : D x∉P) :
    ∃ J : Ideal Phase, J.IsPrime ∧ J<P ∧ J.height≤n ∧ ∀ y∈P, D y=0 → y∈J := by
  have q := core_prime sc d p
  have r := proper_core d a b
  exact ⟨_,q,r,rank_step p q r t,fun _ k w => core_fixed d w k⟩

lemma dot_mem_col {v : V Phase} (h : ∀ i, v i∈P) (y : V Phase) : v ⋆₃ y∈P :=
  P.add_mem (P.add_mem (P.mul_mem_right _ (h _)) (P.mul_mem_right _ (h _))) (P.mul_mem_right _ (h _))

lemma cross_self_comp (a : V Phase) (i) : (a ×₃ unit i) i=0 := by
  rw [←dot_unit (a ×₃ unit i),cross_dot_r]
lemma cross_swap_comp (a : V Phase) (i j) : (a ×₃ unit i) j= -(a ×₃ unit j) i := by
  rw [←dot_unit (a ×₃ unit i),←dot_unit (a ×₃ unit j),cycle_dot,cycle_dot a (unit j),
    cross_flip (unit i)]
  simp only [dot3,Pi.neg_apply]
  ring

lemma two_axes (p : P.IsPrime) : ∃ i j, (Xcol ×₃ unit i) j∉P := by
  by_contra! e
  apply x_sq_out p
  apply dot_mem_col _ Xcol
  intro i
  fin_cases i
  · simpa [cross,unit] using e 1 2
  · simpa [cross,unit] using e 2 0
  · simpa [cross,unit] using e 0 1

variable (m : Data)
lemma drop_two {v : V Phase} {D E : Phase → Phase}
    (p : P.IsPrime) (t : P.height≤n+1+1) {i j} (a : v i∈P) (b : v j∈P)
    (d : Law D) (e : Law E) (t₁ : D (v i)=0) (t₂ : D (v j)∉P) (t₃ : E (v i)∉P) :
    ∃ J : Ideal Phase, J.IsPrime ∧ J≤P ∧ J.height≤n ∧
      ∀ y∈P, D y=0 → E y=0 → y∈J := by
  obtain ⟨Q,q,u,h,r⟩ := drop_one d p t b t₂
  obtain ⟨J,k,l,w,g⟩ := drop_one e q h (r _ a t₁) (fun z => t₃ (u.le z))
  exact ⟨J,k,l.le.trans u.le,w,fun _ x dx ex => g _ (r _ x dx) ex⟩

lemma release_two {ℓ : V ℝ} (p : P.IsPrime) (t : P.height≤3)
    (k : ∀ i, m.errL ℓ i∈P) : ∃ J : Ideal Phase, J.IsPrime ∧ J≤P ∧ J.height≤1 ∧
      ∀ i, normalXY i∈P → normalXY i∈J := by
  obtain ⟨i,j,n⟩ := two_axes p
  have b (a r) : m.impulse (unit a) 0 (m.errL ℓ r)=(Xcol ×₃ unit a) r :=
    congrFun ((m.jShift _ _ ℓ).trans (by rw [cross_zero,add_zero])) r
  have w : (Xcol ×₃ unit j) i∉P := by rw [cross_swap_comp] at n;simpa using n
  obtain ⟨J,q,l,z,r⟩ := drop_two (n:=1) (v:=m.errL ℓ) p (by norm_num;exact t)
    (k i) (k j) (m.impulse_law (unit i) 0) (m.impulse_law (unit j) 0)
    (by rw [b,cross_self_comp]) (by rw [b];exact n) (by rw [b];exact w)
  exact ⟨J,q,l,z,fun a h => r _ h (congrFun (m.fixed_normal _ _) a)
    (congrFun (m.fixed_normal _ _) a)⟩
end
end Three.RealPhase.Data
