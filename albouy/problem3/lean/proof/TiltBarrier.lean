import ConstraintReal

/-! At height five all angular-preserving momentum translations
annihilate the first time derivative of each position equation. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial

variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ}
variable {S : Set Snapshot} {a b : V Phase} {q : Poly ℝ}

def first (m : Data) := m.impulse Xcol 0
def last (m : Data) := m.impulse 0 Ycol

lemma first_L (m : Data) (ℓ : V ℝ) (i) : first m (m.errL ℓ i)=0 := by
  have t := m.jShift Xcol 0 ℓ
  rw [cross_self,cross_zero,add_zero] at t
  exact congrFun t i
lemma last_L (m : Data) (ℓ : V ℝ) (i) : last m (m.errL ℓ i)=0 := by
  have t := m.jShift 0 Ycol ℓ
  rw [cross_zero,cross_self,add_zero] at t
  exact congrFun t i

lemma H₁ (m : Data) (h : ℝ) (a b) :
    m.impulse a b (first m (m.H-sc h))=
    m.c11*(a ⋆₃ Xcol)-m.c12*(b ⋆₃ Xcol) := by
  rw [first,m.impulse_H,dot_zero,add_zero,dif_dot (m.impulse_law _ _),m.impulse_ve1,
    fixed_x a b,dot_zero,add_zero,sub_dot,mul_dot,mul_dot]
lemma H₂ (m : Data) (h : ℝ) (a b) :
    m.impulse a b (last m (m.H-sc h))=
    m.c22*(b ⋆₃ Ycol)-m.c12*(a ⋆₃ Ycol) := by
  rw [last,m.impulse_H,dot_zero,zero_add,dif_dot (m.impulse_law _ _),m.impulse_ve2,
    fixed_y a b,dot_zero,add_zero,sub_dot,mul_dot,mul_dot]

lemma x_out (p : P.IsPrime) : first m (first m (m.H-sc h))∉P := by
  change m.impulse Xcol 0 (first m _)∉P
  rw [H₁,zero_dot,mul_zero,sub_zero]
  exact p.mul_notMem (scalar_out p (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂)).ne')
    (x_sq_out p)

lemma positive (m : Data) (x y : V ℝ) {d e : ℝ} (l : d≠0) (v : y≠0) :
    0<d^2*((m.m₂⁻¹+m.m₃⁻¹)*(y ⋆₃ y))-
    d*e*(-(m.m₂⁻¹*(y ⋆₃ x)) + -(m.m₂⁻¹*(x ⋆₃ y)))+
    e^2*((m.m₁⁻¹+m.m₂⁻¹)*(x ⋆₃ x)) := by
  have nn (w : V ℝ) : 0≤w ⋆₃ w := by
    by_cases z : w=0
    · rw [z,zero_dot]
    exact (norm_positive z).le
  have r := add_pos_of_nonneg_of_pos (add_nonneg
    (mul_nonneg (inv_pos.mpr m.h₁).le (nn (e • x)))
    (mul_nonneg (inv_pos.mpr m.h₂).le (nn (e • x+d • y))))
    (mul_pos (inv_pos.mpr m.h₃) (norm_positive (smul_ne_zero l v)))
  simp only [add_dot,dot_add,mul_dot,dot_mul] at r
  linear_combination r

lemma first_zero (k : Low m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (g : m.derivative (C (pos q))∈P) :
    first m (m.derivative (C (pos q)))∈P := by
  by_contra n
  let f := m.derivative (C (pos q))
  let d := first m f
  let e := last m f
  have t := curvature k fixed_x fixed_zero fixed_zero fixed_y g n
    (fun i => by change first m (m.errL ℓ i)∈P;rw [first_L];exact P.zero_mem)
    (fun i => by change last m (m.errL ℓ i)∈P;rw [last_L];exact P.zero_mem)
  have u : d^2*(m.c22*(Ycol ⋆₃ Ycol))-d*e*
      (-(m.c12*(Ycol ⋆₃ Xcol)) + -(m.c12*(Xcol ⋆₃ Ycol)))+
      e^2*(m.c11*(Xcol ⋆₃ Xcol))∈P := by
    dsimp only at t
    have v (a b) : m.impulse a b (m.impulse Xcol 0 (m.H-sc h))=_ := H₁ m h a b
    have w (a b) : m.impulse a b (m.impulse 0 Ycol (m.H-sc h))=_ := H₂ m h a b
    simp only [v,w,zero_dot,mul_zero,sub_zero,zero_sub] at t
    exact t
  obtain ⟨r,y,b,c⟩ := detect p u (show d∉P from n)
  have v : observe (relative r) ∘ Ycol≠0 := by
    intro a
    have j := ((root_unit .y).mul (root_unit .y)).map (observe (relative r))
    rw [root_square,map_dot,show observe (relative r) ∘ edgeP .y=0 from a,zero_dot] at j
    exact j.ne_zero rfl
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,c11,c12,c22,read_scalar (ok _ y),map_dot] at b
  exact (positive m _ _ c v (e:=observe (relative r) e)).ne' b

theorem allowed (k : Low m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (g : m.derivative (C (pos q))∈P)
    (fa : fixed m a) (fb : fixed m b) (l : ∀ i, m.impulse a b (m.errL ℓ i)∈P) :
    m.impulse a b (m.derivative (C (pos q)))∈P := by
  by_contra n
  have t := curvature k fa fb fixed_x fixed_zero g n l
    (fun i => by change first m (m.errL ℓ i)∈P;rw [first_L];exact P.zero_mem)
  let f := m.derivative (C (pos q))
  let D := m.impulse a b
  let E := first m
  let H := m.H-sc h
  have w : E f∈P := first_zero k p ok g
  change (D f)^2*E (E H) - D f*E f*(E (D H)+D (E H)) + (E f)^2*D (D H)∈P at t
  have u : (D f)^2*E (E H)∈P := by
    have a := P.sub_mem t (P.mul_mem_right (D (D H)) (P.pow_mem_of_mem w 2 (by decide)))
    have b := P.add_mem a (P.mul_mem_right (E (D H)+D (E H)) (P.mul_mem_left (D f) w))
    simpa only [add_sub_cancel_right,sub_add_cancel] using b
  exact k.prime.mul_notMem (fun z => n (k.prime.mem_of_pow_mem 2 z)) (x_out k.prime) u

#print axioms allowed
end
end Three.RealPhase.Data.Restriction
