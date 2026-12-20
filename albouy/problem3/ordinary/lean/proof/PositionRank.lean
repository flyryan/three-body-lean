import Remaining

/-! If a position equation belongs to an invariant prime, its first
derivative gives a linear constraint that stays nonzero over the
generic point of the position projection. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {P : Ideal Phase} {m : Data}

lemma visible (p : P.IsPrime) (v : ¬ Horizontal P) :
    ∃ q : Poly ℝ, C (pos q)∈P ∧ ∃ i, C (pos (pderiv i q))∉P := by
  classical
  unfold Horizontal at v
  push Not at v
  obtain ⟨b,n,t⟩ := v
  have nz : (b:K)≠0 := fun e => n (Subtype.ext e)
  obtain ⟨f,k,r⟩ := chart.clears domain_positions streaming.choose_spec.1
    streaming.choose_spec.2 (b:K)⁻¹
  let a : domain := ⟨_,r⟩
  have e : pos f=a*b := by
    apply Subtype.ext
    change positions f=chart.atQ f*(b:K)⁻¹*(b:K)
    rw [pos_eval,inv_mul_cancel_right₀ nz]
  let B (d : ℕ) := ∃ u : Poly ℝ, u≠0 ∧ C (pos u)∈P ∧ u.totalDegree=d
  have ne : ∃ d, B d := ⟨_,f,fun z => k (by rw [z,map_zero]),by
    rw [e,map_mul];exact P.mul_mem_left _ t,rfl⟩
  obtain ⟨q,h,w,y⟩ := Nat.find_spec ne
  refine ⟨q,w,?_⟩
  by_contra! no
  have dx (i : Idx) : pderiv i q=0 := by
    by_contra bad
    have le := Nat.find_min' ne (show B (pderiv i q).totalDegree from
      ⟨_,bad,no i,rfl⟩)
    have deg := deg_pderiv i q
    have z : q.totalDegree=0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp z,pderiv_C] at bad
    exact bad rfl
  have y0 := no_partial dx
  have n0 : q.coeff 0≠0 := fun z => h (y0.trans (by rw [z,map_zero]))
  rw [y0] at w
  exact scalar_out p n0 w

def lin (b : Idx → domain) : Phase := ∑ i, C (b i)*X i

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
lemma derivative_position (m : Data) (p : Poly ℝ) :
    m.derivative (C (pos p))=lin (fun i => pos (pderiv i p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have a0 : m.derivative (C (pos (C a)))=0 := m.Dconst a
    rw [a0]
    simp [lin]
  | add f g u v =>
    rw [map_add,map_add,m.law.add,u,v]
    simp only [lin,map_add,add_mul,Finset.sum_add_distrib]
  | mul_X f j u =>
    have a : m.derivative (C (pos (X j)))=X j := m.Dq j
    have k (i) : C (pos (pderiv i (X j)))=(if j=i then 1 else 0 : Phase) := by
      by_cases n : j=i
      · subst j;simp
      · simp [pderiv_X_of_ne n,n]
    rw [map_mul,map_mul,prodD m.law,u,a]
    simp only [lin,pderiv_mul,map_add,map_mul,add_mul,k,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _;ring
    · simp [mul_ite,ite_mul]

lemma position_equation (p : P.IsPrime) (s : m.Invariant P) (v : ¬ Horizontal P) :
    ∃ b : Idx → domain, lin b∈P ∧ ∃ i, C (b i)∉P := by
  obtain ⟨q,a,i,u⟩ := visible p v
  exact ⟨_,(m.derivative_position q) ▸ s _ a,i,u⟩

#print axioms position_equation
end
end Three.RealPhase.Data
