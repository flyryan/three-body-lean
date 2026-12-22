import RankDrop

/-! Two independent position constraints at collinearity.  The
differentiations in the second edge are genuine derivations of the
distance algebra, obtained as commutators with Newton's derivative. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial
variable (m : Data) {P : Ideal Phase}

def moveY (i : Fin 3) := bracket (derivVec (pack 0 (unit i : V Phase))) m.derivative
lemma moveY_law (i) : Law (m.moveY i) := law_bracket (deriv_law _) m.law
lemma moveX_zero (i) : m.moveY i ∘ Xcol=0 := by
  funext j
  change bracket _ m.derivative (C (Q (.inl j)))=0
  rw [bracket,m.Dq,derivVec_X,derivVec_C,m.law.zero,sub_zero]
  rfl
lemma moveY_unit (i) : m.moveY i ∘ Ycol=unit i := by
  funext j
  change bracket _ m.derivative (C (Q (.inr j)))=_
  rw [bracket,m.Dq,derivVec_X,derivVec_C,m.law.zero,sub_zero]
  rfl
lemma move_normal (i j) : m.moveY i (normalXY j)=(Xcol ×₃ unit i) j := by
  have k : m.moveY i ∘ normalXY=Xcol ×₃ unit i := by
    rw [normalXY,dif_cross (m.moveY_law i),m.moveX_zero,m.moveY_unit,zero_cross,zero_add]
  exact congrFun k j

include m in
lemma collinear_lower (p : P.IsPrime) (k : ∀ i, normalXY i∈P) : 2≤P.height := by
  obtain ⟨i,j,b⟩ := two_axes p
  rw [show (2:ℕ∞)=1+1 by norm_num]
  apply gain (m.moveY_law i) p (k j) (by rw [m.move_normal]; exact b)
  intro q r
  have z := core_fixed (m.moveY_law i) (show m.moveY i (normalXY i)=0 by
    rw [m.move_normal,cross_self_comp]) (k i)
  have u : m.moveY j (normalXY i)∉core (m.moveY_law i) P := by
    rw [m.move_normal,cross_swap_comp]
    intro e
    exact b (by simpa using r e)
  simpa using gain (m.moveY_law j) q z u (n:=0) (fun _ _ => bot_le)

lemma noncol_low {ℓ : V ℝ} (p : P.IsPrime) (k : ∀ i, m.errL ℓ i∈P) (t : P.height≤3) :
    ∃ i, normalXY i∉P := by
  by_contra! g
  obtain ⟨J,j,_,u,w⟩ := m.release_two p t k
  have b := (m.collinear_lower j (fun i => w i (g i))).trans u
  norm_num at b

lemma dot_x_imp (a b : V Phase) (ℓ) :
    m.impulse a b (m.errL ℓ ⋆₃ Xcol)=(Ycol ×₃ b) ⋆₃ Xcol := by
  rw [dif_dot (m.impulse_law a b),m.jShift,show m.impulse a b ∘ Xcol=0 from m.fixed_col _ _ _,
    dot_zero,add_zero,add_dot,cross_dot_l,zero_add]
lemma dot_y_imp (a b : V Phase) (ℓ) :
    m.impulse a b (m.errL ℓ ⋆₃ Ycol)=(Xcol ×₃ a) ⋆₃ Ycol := by
  rw [dif_dot (m.impulse_law a b),m.jShift,show m.impulse a b ∘ Ycol=0 from m.fixed_col _ _ _,
    dot_zero,add_zero,add_dot,cross_dot_l,add_zero]

lemma basis_imp (a b) (ℓ) (i) :
    m.impulse a b (m.errL ℓ i)=(Xcol ×₃ a+Ycol ×₃ b) i := congrFun (m.jShift a b ℓ) i
end
end Three.RealPhase.Data
