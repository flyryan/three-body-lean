import Momenta

/-! Energy and angular momentum evaluated at Cartesian data. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

def kinetic (v : Triple) : ℝ :=
  (2:ℝ)⁻¹*(m.m₁*(v.a ⋆₃ v.a)+m.m₂*(v.b ⋆₃ v.b)+m.m₃*(v.c ⋆₃ v.c))
def potential (p : Triple) : ℝ :=
  m.G*m.m₁*m.m₂/len (p.b-p.a) + m.G*m.m₂*m.m₃/len (p.c-p.b) + m.G*m.m₁*m.m₃/len (p.c-p.a)
def energy (p v : Triple) := m.kinetic v - m.potential p
def angular (p v : Triple) :=
  m.m₁ • (p.a ×₃ v.a) + m.m₂ • (p.b ×₃ v.b) + m.m₃ • (p.c ×₃ v.c)

variable {q : Point} (a : Apart q) {v : Triple} (c : m.Centered v)
include c in
lemma value_p₁ : atState a v.pair ∘ m.P₁=(-m.m₁) • v.a := by
  rw [P₁,smap,map_addv,smap,smap,at_C,at_C,at_C,value_line,value_line,value_line,
    at_v,at_v,v.ex,v.ey]
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  apply mul_left_cancel₀ m.det_pos.ne'
  rw [mul_inv_cancel_left₀ m.det_pos.ne']
  have u := m.h₁.ne'
  have w := m.h₂.ne'
  have z := m.h₃.ne'
  unfold det
  field_simp
  linear_combination m.centered_at c j

include c in
lemma value_p₂ : atState a v.pair ∘ m.P₂=m.m₃ • v.c := by
  rw [P₂,smap,map_addv,smap,smap,at_C,at_C,at_C,value_line,value_line,value_line,
    at_v,at_v,v.ex,v.ey]
  funext j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  apply mul_left_cancel₀ m.det_pos.ne'
  rw [mul_inv_cancel_left₀ m.det_pos.ne']
  have u := m.h₁.ne'
  have w := m.h₂.ne'
  have z := m.h₃.ne'
  unfold det
  field_simp
  linear_combination -(m.centered_at c j)

include c in
lemma value_T : atState a v.pair m.T=m.kinetic v := by
  rw [T,map_mul,at_C,value_line,map_add,map_dot,map_dot,at_v,at_v,m.value_p₁ a c,
    m.value_p₂ a c,v.ex,v.ey,kinetic]
  have k := congrArg (dot3 v.b) c
  rw [dot_zero,dot_add,dot_add,dot_mul,dot_mul,dot_mul] at k
  rw [dot_mul,dot_mul,sub_dot,sub_dot]
  linear_combination - (2:ℝ)⁻¹ * k

lemma value_term (e) : value a (m.term e)=m.coupling e/dist q e := by
  rw [term,map_mul,value_line,value_inv,div_eq_mul_inv]

variable {p : Triple} (h : Apart p.pair)
lemma value_U (w) : atState h w m.U=m.potential p := by
  rw [U,at_C,map_add,map_add,m.value_term,m.value_term,m.value_term,p.dist_x,p.dist_y,p.dist_z]
  rfl

include c in
theorem value_H : atState h v.pair m.H=m.energy p v := by
  rw [H,map_sub,m.value_T h c,m.value_U,energy]

include c in
theorem value_L : atState h v.pair ∘ m.L=m.angular p v := by
  rw [L,map_addv,map_cross,map_cross,at_q,at_q,m.value_p₁ h c,m.value_p₂ h c,p.ex,p.ey]
  have k (i j : Fin 3) := congrArg (fun t : V ℝ => p.b i * t j) c
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_zero] at k
  funext i
  fin_cases i <;> simp [angular,cross]
  · linear_combination k 2 1 - k 1 2
  · linear_combination k 0 2 - k 2 0
  · linear_combination k 1 0 - k 0 1

def readForms (p v : Triple) : Option (Fin 3) → ℝ
  | none => m.energy p v
  | some i => m.angular p v i

include c in
theorem value_relation (F) :
    atState h v.pair (m.relation F)=eval (m.readForms p v) F := by
  have e : (atState h v.pair).comp m.relation=eval (m.readForms p v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,m.rel_C,at_C,value_line,eval_C]
    · intro j
      rw [RingHom.comp_apply,eval_X]
      cases j with
      | none => exact (congrArg (atState h v.pair) m.rel_H).trans (m.value_H c h)
      | some i => exact (congrArg (atState h v.pair) (m.rel_L i)).trans (congrFun (m.value_L c h) i)
  exact DFunLike.congr_fun e F

#print axioms value_relation
end
end Three.RealPhase.Data
