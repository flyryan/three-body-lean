module

public import Compass.Chords

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- The three chords test a fixed action on all six differences. -/
lemma action (a : All i j k l) (d : V ℝ) (e : Bool) :
    Linked σ d e u ↔
      u i-u j=move d e (u (σ i)-u (σ j)) ∧
      u k-u l=move d e (u (σ k)-u (σ l)) ∧
      bridge i j k l u=move d e (bridge (σ i) (σ j) (σ k) (σ l) u) := by
  have p:=three_equal (u:=u) (b:=fun h=>move d e (u (σ h))) a
  simp only [bridge,←move_add,←move_sub] at p
  exact p

lemma single (a : All i j k l) :
    Linked (Equiv.swap i j) d false u ↔
      mirror d (u i-u j)=u i-u j ∧ mirror d (u k-u l)= -(u k-u l) ∧
      mirror d (bridge i j k l u)= -bridge i j k l u := by
  rw [action a,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne a.ik.symm a.jk.symm,
    Equiv.swap_apply_of_ne_of_ne a.il.symm a.jl.symm,
    show bridge j i k l u=bridge i j k l u by unfold bridge;rw [add_comm (u j) (u i)]]
  simp only [move,Bool.false_eq_true,ite_false,mirror,sub_dotProduct]
  have w : (2*((u j ⬝ᵥ d)-(u i ⬝ᵥ d))/(d ⬝ᵥ d)) =
      -(2*((u i ⬝ᵥ d)-(u j ⬝ᵥ d))/(d ⬝ᵥ d)) := by ring
  rw [w,neg_smul]
  have t (x y : V ℝ) : x= -(y) ↔ y= -x := by rw [eq_neg_iff_add_eq_zero,
    eq_neg_iff_add_eq_zero,add_comm]
  rw [show -(u j-u i - -((2*(u i ⬝ᵥ d-u j ⬝ᵥ d)/(d ⬝ᵥ d)) • d)) =
    u i-u j - (2*(u i ⬝ᵥ d-u j ⬝ᵥ d)/(d ⬝ᵥ d)) • d by abel]
  exact and_congr eq_comm (and_congr (t _ _) (t _ _))

lemma double (a : All i j k l) :
    Linked (opposite i k j l) d true u ↔
      mirror d (u i-u j)= -(u i-u j) ∧ mirror d (u k-u l)= -(u k-u l) ∧
      mirror d (bridge i j k l u)=bridge i j k l u := by
  obtain ⟨p,q,r,s⟩:=a.mid.values
  have z (x y : V ℝ) : move d true (y-x) = -mirror d (x-y) := by
    rw [←neg_sub x y, ←neg_one_smul ℝ (x-y),move_smul,neg_one_smul]
    rfl
  have t (x y : V ℝ) : x= -y ↔ y= -x := by rw [eq_neg_iff_add_eq_zero,
    eq_neg_iff_add_eq_zero,add_comm]
  rw [action a,p,q,r,s,z,z,show bridge j i l k u=bridge i j k l u by unfold bridge;abel]
  exact and_congr (t _ _) (and_congr (t _ _) eq_comm)

end Compass
