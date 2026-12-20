import TriangleFormQuotient

/-! Three angular-momentum preserving shifts and the linear combination used for polarization. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


variable {a b c e : V Phase}

theorem fixed_add (a₀ : fixed m a) (b₀ : fixed m b) : fixed m (a+b) := by
  intro x y
  rw [dif_add (m.impulse_law x y),a₀ x y,b₀ x y,add_zero]

theorem turn (m : Data) (ℓ : V ℝ) (i) :
    m.impulse Ycol Xcol (m.errL ℓ i) = 0 := by
  have t := m.jShift Ycol Xcol ℓ
  rw [cross_flip Ycol Xcol,add_neg_cancel] at t
  exact congrFun t i

theorem plus (m : Data) (f : Phase) :
    m.impulse Ycol (Ycol+Xcol) f = last m f + m.impulse Ycol Xcol f := by
  have u : pack (m.c11 • Ycol-m.c12 • (Ycol+Xcol)) (m.c22 • (Ycol+Xcol)-m.c12 • Ycol)
      = pack (m.c11 • (0:V Phase)-m.c12 • Ycol) (m.c22 • Ycol-m.c12 • (0:V Phase)) +
        pack (m.c11 • Ycol-m.c12 • Xcol) (m.c22 • Xcol-m.c12 • Ycol) := by
    funext i
    cases i <;> simp [pack] <;> ring
  unfold last impulse
  rw [u]
  simp only [derivVec,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem combined (m : Data) (ℓ : V ℝ) (i) :
    m.impulse Ycol (Ycol + Xcol) (m.errL ℓ i) = 0 := by
  rw [plus,last_L,turn,zero_add]

def entry (m : Data) (a b c e : V Phase) :=
  m.c11*(a ⋆₃ c) - m.c12*(b ⋆₃ c) + (m.c22*(b ⋆₃ e) - m.c12*(a ⋆₃ e))

theorem hessian (m : Data) (h : ℝ) (a b : V Phase) (u : fixed m c) (v : fixed m e) :
    m.impulse a b (m.impulse c e (m.H-sc h)) = entry m a b c e := by
  rw [m.impulse_H,(m.impulse_law a b).add,dif_dot (m.impulse_law _ _),
    dif_dot (m.impulse_law _ _),m.impulse_ve1,m.impulse_ve2,u a b,v a b]
  simp only [entry,dot_zero,add_zero,sub_dot,mul_dot]

theorem swap (m : Data) (a b c e : V Phase) : entry m a b c e = entry m c e a b := by
  unfold entry
  rw [dot_comm c a,dot_comm e a,dot_comm e b,dot_comm c b]
  ring

end
end Three.TriangleForm
