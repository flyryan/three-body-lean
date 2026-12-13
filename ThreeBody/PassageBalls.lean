module

public import ThreeBody.BlockMatching
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # Passage equations on closed balls from derivative estimates

The hypotheses here are local to a single ordinary passage. A common
radius and the same derivative bounds suffice for an arbitrary list.
The iteration acts on *all* the section variables simultaneously.
-/
@[expose] public section
noncomputable section
open Metric Set
namespace ThreeBody.Matching

abbrev Ball (X : Type*) [NormedAddCommGroup X] (r : ℝ) := ↥(closedBall (0 : X) r)

variable {A B I : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {r : ℝ}

/-- Output and derivative bounds in the maximum norm on the product. -/
structure LocalRule (P : Rule A B) (r : ℝ) : Prop where
  maps : MapsTo P (closedBall 0 r) (closedBall 0 r)
  diff : ∀ x ∈ closedBall 0 r, DifferentiableAt ℝ P x
  norm : ∀ x ∈ closedBall 0 r, ‖fderiv ℝ P x‖ ≤ 1/3

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma joint_ball (x : Ball A r × Ball B r) :
    ((x.1.val,x.2.val) : A × B) ∈ closedBall 0 r := by
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le (mem_closedBall.mp x.1.property) (mem_closedBall.mp x.2.property)

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma size_bound (x z : Ball A r × Ball B r) : dist x z ≤ 2*r := by
  change dist (x.1.val,x.2.val) (z.1.val,z.2.val) ≤ _
  have q := dist_triangle_right (x.1.val,x.2.val) (z.1.val,z.2.val) (0 : A × B)
  rw [two_mul]
  exact q.trans (add_le_add (mem_closedBall.mp (joint_ball x)) (mem_closedBall.mp (joint_ball z)))

namespace LocalRule
variable {P : Rule A B} (C : LocalRule P r)

def restrict (x : Ball A r × Ball B r) : Ball A r × Ball B r :=
  let y := P (x.1,x.2)
  have h : dist y 0 ≤ r := mem_closedBall.mp (C.maps (joint_ball x))
  (⟨y.1,mem_closedBall.mpr (max_le_iff.mp h).1⟩,⟨y.2,mem_closedBall.mpr (max_le_iff.mp h).2⟩)

theorem small : Small C.restrict := by
  intro x z
  change dist (P (x.1.val,x.2.val)) (P (z.1.val,z.2.val)) ≤
    1/3 * dist (x.1.val,x.2.val) (z.1.val,z.2.val)
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le C.diff C.norm
    (convex_closedBall (0 : A × B) r) (joint_ball z) (joint_ball x)

theorem simultaneous [CompleteSpace A] [CompleteSpace B]
    (hr : 0 ≤ r) (s : I ≃ I) (P : I → Rule A B) (h : ∀ i, LocalRule (P i) r) :
    ∃! z, Matches s (fun i => (h i).restrict) z := by
  let _ : Nonempty (Ball A r) := ⟨⟨0, mem_closedBall_self hr⟩⟩
  let _ : Nonempty (Ball B r) := ⟨⟨0, mem_closedBall_self hr⟩⟩
  let _ : CompleteSpace (Ball A r) := isClosed_closedBall.completeSpace_coe
  let _ : CompleteSpace (Ball B r) := isClosed_closedBall.completeSpace_coe
  exact close (A := Ball A r) (B := Ball B r) (R := fun i => (h i).restrict)
    (by positivity : 0 ≤ 2*r) (size_bound (A := A) (B := B) (r := r)) s (fun i => (h i).small)

end LocalRule
end ThreeBody.Matching
