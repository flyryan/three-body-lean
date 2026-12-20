module

public import VelocityTriangle.Reading

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

lemma reverse_edge {x:Four.Row ι ℝ} {π:Equiv.Perm ι} {b:Bool} (h:n ⬝ᵥ n=1)
    (e:Fin 4 ≃ ι) (s:π (e 2)=e 3) (t:π (e 3)=e 2)
    (j:π (e 0)=if b then e 1 else e 0) (k:π (e 1)=if b then e 0 else e 1)
    (l:Four.Linked π n b x) :
    x (e 1)-x (e 0) = ((x (e 1)-x (e 0)) ⬝ᵥ n) • n ∧
    (if b then x (e 2)-x (e 3)=((x (e 2)-x (e 3)) ⬝ᵥ n) • n
     else (x (e 2)-x (e 3)) ⬝ᵥ n=0) := by
  have u:=l (e 1) (e 0)
  have v:=l (e 2) (e 3)
  have mn (b:Bool) (a z:V ℝ) : move n b (a-z) = -move n b (z-a) := by
    rw [move_sub,move_sub,neg_sub]
  rw [s,t,mn] at v
  constructor
  · apply normal_edge h
    rw [k,j] at u
    cases b
    · simp only [Bool.false_eq_true,ite_false] at u
      exact neg_eq_iff_eq_neg.mp u.symm
    · rw [ite_eq_left rfl,ite_eq_left rfl,mn] at u
      exact neg_eq_iff_eq_neg.mp u.symm
  · cases b
    · apply straight_edge h
      simpa [move] using v.symm
    · exact normal_edge h (neg_eq_iff_eq_neg.mp v.symm)

end VelocityTriangle
