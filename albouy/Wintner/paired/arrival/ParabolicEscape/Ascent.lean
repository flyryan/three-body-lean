module

public import ParabolicEscape.Silent

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix

def coefficient (a b:ℝ) : ℝ := (9*(a+b)/2:ℝ)^(1/3:ℝ)
lemma coeff_pos (p:0<a) (q:0<b) : 0<coefficient a b := by
  unfold coefficient
  positivity

lemma coeff_cube (p:0<a) (q:0<b) : 9*(a+b)=2*coefficient a b ^ 3 := by
  unfold coefficient
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num
  ring

theorem concrete (p:0<a) (q:0<b) (c:ℝ) : Outline (coefficient a b)
    (pairForce a b) rays (split a b (coefficient a b)) offset (regular a b c) := by
  have i:=coeff_pos p q
  have k:=coeff_cube p q
  exact ⟨i,by rw [line_norm p q,k],rfl,rfl,rfl,regular_first,
    lead p q i k, fun _ g v=>regular_scale a b c g v,silent p q _ _⟩

/-- There is a solution in the five-coordinate chart. The final
    transverse component tends to one instead of vanishing. -/
theorem ascent (p:0<a) (q:0<b) (c:ℝ) :
    ∃ x v, Tail (coefficient a b) (pairForce a b) rays (regular a b c) x v := by
  exact existence (concrete p q c) rfl rfl regular_last rfl

end ParabolicEscape
