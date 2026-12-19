import RadialRigid

/-! A rigid instantaneous rotation with zero angular momentum has
zero velocity at each mass. Equal angular vectors therefore make the
radial readings injective at any specified noncollinear position. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Restriction

variable {m : Data} {q u w : Triple} {h : ℝ} {ℓ : V ℝ}

lemma work (x l : V ℝ) : (x ×₃ (x ×₃ l)) ⋆₃ l= -((x ×₃ l) ⋆₃ (x ×₃ l)) := by
  rw [cycle_dot,cycle_dot,cross_flip l x]
  simp only [dot3,Pi.neg_apply]
  ring

lemma difference_angular (m : Data) (q u w : Triple) :
    m.angular q (difference u w)=m.angular q u-m.angular q w := by
  simp only [angular,difference,cross_diff,smul_sub]
  abel

lemma idle {l} (j : m.angular q (rotated q l)=0) :
    rotated q l=(⟨0,0,0⟩ : Triple) := by
  have k := congrArg (· ⋆₃ l) j
  simp only [angular,rotated,add_dot,mul_dot,work,zero_dot] at k
  have r (x : V ℝ) (a : ℝ) (b : 0<a) (h : a*(x ⋆₃ x)≤0) : x=0 := by
    by_contra n
    exact (mul_pos b (norm_positive n)).not_ge h
  have a := mul_nonneg m.h₁.le (RealPhase.sq_nonneg (q.a ×₃ l))
  have b := mul_nonneg m.h₂.le (RealPhase.sq_nonneg (q.b ×₃ l))
  have c := mul_nonneg m.h₃.le (RealPhase.sq_nonneg (q.c ×₃ l))
  exact Triple.ext (r (q.a ×₃ l) _ m.h₁ (by linarith)) (r (q.b ×₃ l) _ m.h₂ (by linarith))
    (r (q.c ×₃ l) _ m.h₃ (by linarith))

theorem reconstruct (a : (q,u)∈m.shell h ℓ) (b : (q,w)∈m.shell h ℓ)
    (n : (q.b-q.a) ×₃ (q.c-q.b)≠0) (e : radial (q,u)=radial (q,w)) : u=w := by
  obtain ⟨l,t⟩ := rigid a.1.2.1 a.1.2.2 b.1.2.2 n e
  have r : m.angular q u=m.angular q w := a.2.2.trans b.2.2.symm
  have j : m.angular q (rotated q l)=0 := by rw [←t,difference_angular,r,sub_self]
  have z := t.trans (idle j)
  exact Triple.ext (sub_eq_zero.mp (congrArg Triple.a z)) (sub_eq_zero.mp (congrArg Triple.b z))
    (sub_eq_zero.mp (congrArg Triple.c z))

#print axioms reconstruct
end
end Three.RealPhase.Data.Radial
