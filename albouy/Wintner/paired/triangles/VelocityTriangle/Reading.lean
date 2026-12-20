module

public import VelocityTriangle.Reflect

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

lemma reading_reflection (z:ℝ) (x:Chart) :
    reading (Equiv.refl (Fin 4)) (Facing.points z x)=2*x 0*x 2 := by
  simp [reading,Facing.points,dotProduct,Fin.sum_univ_succ]
  ring

/-- Equality in the reversed edge equation fixes a direction even
    when the two edge lengths differ. -/
lemma normal_edge (h:n ⬝ᵥ n=1) (p:mirror n u = -u) : u=(u ⬝ᵥ n) • n := by
  rw [mirror,h,div_one] at p
  have k:=(sub_eq_iff_eq_add.mp p)
  suffices (2:ℝ) • u= (2:ℝ) • ((u ⬝ᵥ n) • n) from
    (smul_right_injective (V ℝ) (by norm_num : (2:ℝ)≠0)) this
  rw [smul_smul]
  have l:=congrArg (fun v=>v+u) k
  rw [add_assoc,add_comm ((2*(u ⬝ᵥ n)) • n),←add_assoc,neg_add_cancel,zero_add] at l
  rw [two_smul]; exact l

lemma straight_edge (h:n ⬝ᵥ n=1) (p:mirror n u = u) : u ⬝ᵥ n=0 := by
  have v:=congrArg (fun x=>x ⬝ᵥ n) p
  simp only [mirror,h,div_one,sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_one] at v
  linarith

end VelocityTriangle
