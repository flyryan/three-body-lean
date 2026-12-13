module

public import ThreeBody.RayCenter

/-! # Reversing the two outer labels -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

def swap (M : Masses) : Masses :=
  ⟨M.m₃,M.m₂,M.m₁,M.G,M.h₃,M.h₂,M.h₁,M.grav⟩

def mirror (P : Track) : Track :=
  {P with x := fun t => 1-P.x t, p := fun t => -P.p t}

lemma W_swap (M : Masses) (x : ℝ) : W (swap M) (1-x) = -W M x := by
  simp only [W,swap,sub_sub_cancel]
  ring

lemma J_swap (M : Masses) (x : ℝ) : J (swap M) (1-x) = J M x := by
  simp only [J,swap,sub_sub_cancel]
  ring

lemma A_swap (M : Masses) (x : ℝ) : A (swap M) (1-x) = -A M x := by
  simp only [A,swap,sub_sub_cancel]
  ring

lemma V_swap (M : Masses) (x : ℝ) : V (swap M) (1-x) = V M x := by
  simp only [V,swap,sub_sub_cancel]
  ring

lemma B_swap (M : Masses) (x : ℝ) : B (swap M) (1-x) = B M x := by
  simp only [B,load,g,swap,sub_sub_cancel]
  ring

lemma C_swap (M : Masses) : C (swap M) = C M := by unfold C swap;dsimp;ring

lemma total_swap (M : Masses) : (swap M).total = M.total := by unfold Masses.total swap;dsimp;ring

variable {P Q : Track}

theorem Regular.mirror (H : Regular M h T P) : Regular (swap M) h T (Cut.mirror P) := by
  refine ⟨H.energy,H.time,neg_eq_zero.mpr H.rest,H.still,H.radius,H.radial,H.clock,H.tick,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨sub_pos.mpr (H.inside t ht).2,sub_lt_self _ (H.inside t ht).1⟩
  · intro t ht
    simpa only [Cut.mirror,mul_neg] using! (H.dx t ht).const_sub 1
  · intro t ht
    convert! (H.dp t ht).neg using 1
    simp only [Cut.mirror,W_swap]
    ring
  · intro t ht
    simp only [Cut.mirror,kinetic,J_swap,A_swap,C_swap,V_swap,total_swap]
    have he := H.conserved t ht
    unfold kinetic at he
    linarith only [he]
  intro t ht
  simpa only [Cut.mirror,J_swap,A_swap,neg_mul_neg] using H.inward t ht

theorem Focus.mirror (H : Focus M h T P) : Focus (swap M) h T (Cut.mirror P) := by
  refine ⟨H.toRegular.mirror,H.zero,?_,H.stop⟩
  intro t ht
  convert! H.dk t ht using 1
  simp only [Cut.mirror,rhs,drift,restoring,J_swap,A_swap,C_swap,B_swap]
  ring

lemma Regular.leftward (H : Regular M h T P) (hw : W M (P.x 0) ≤ 0) (ht : t ∈ Icc 0 T) :
    P.x t ≤ P.x 0 := by
  have h := H.mirror.rightward
    (by rw [show (Cut.mirror P).x 0 = 1 - P.x 0 from rfl,W_swap];exact neg_nonneg.mpr hw) ht
  exact (sub_le_sub_iff_left 1).mp h

/-- Holds for two distinct, ordered collinear releases at the same energy. -/
def Separate (P Q : Track) (T S : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ u ∈ Ioc 0 S, P.x t = Q.x u → P.r t ≠ Q.r u

lemma Separate.flip (H : Separate P Q T S) : Separate (mirror Q) (mirror P) S T :=
  fun t ht u hu he => Ne.symm (H u hu t ht (sub_right_inj.mp he).symm)

end ThreeBody.Release.Cut
