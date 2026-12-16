module

public import ThreeBody.SpatialWeighOrdered

/-! # Three independent linear equations off the collinear and equilateral shapes -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

variable {A B C x y z u v w p q r a b c : ℝ}

lemma rotate (A B C : ℝ) : weight A B C = weight B C A := by
  unfold weight variation
  ring

lemma flip (A B C : ℝ) : weight A B C = weight B A C := by
  unfold weight variation
  ring

lemma weight_pos (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (ht : ¬(A=B ∧ B=C)) :
    0 < weight A B C := by
  have aux : A ≠ B ∨ B ≠ C := by tauto
  rcases le_total B A with h|h
  · rcases le_total C B with g|g
    · exact ordered hc g h (by rcases aux with u|u <;> grind)
    rcases le_total C A with k|k
    · rw [rotate,rotate,flip]
      exact ordered hb g k (by rcases aux with u|u <;> grind)
    rw [rotate,rotate]
    exact ordered hb h k (by rcases aux with u|u <;> grind)
  rcases le_total C A with g|g
  · rw [flip]
    exact ordered hc g h (by rcases aux with u|u <;> grind)
  rcases le_total C B with k|k
  · rw [rotate]
    exact ordered ha g k (by rcases aux with u|u <;> grind)
  rw [rotate,flip]
  exact ordered ha h k (by rcases aux with u|u <;> grind)

def impulse (A B C : ℝ) := response A B C (cube A) (cube B) (cube C)

theorem nonsingular (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hs : 0 < area A B C)
    (ht : ¬(A=B ∧ B=C))
    (hu : impulse A B C*u = A*cube A*(u+v+w))
    (hv : impulse B C A*v = B*cube B*(u+v+w))
    (hw : impulse C A B*w = C*cube C*(u+v+w)) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  refine kernel_unique hu hv hw ?_
  have h := mul_pos hs (weight_pos ha hb hc ht)
  rw [weight,←factorization] at h
  exact (mul_ne_zero_iff.mp h.ne').2

end ThreeBody.Space.Weighing
