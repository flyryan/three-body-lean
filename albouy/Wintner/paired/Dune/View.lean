module

public import Skiff.Answer
public import Quay.Coast

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {Y D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
structure View (Z W N:V ℝ) : Prop where
  line : Z ⬝ᵥ Z=1
  up : N ⬝ᵥ N=1
  norm : N ⬝ᵥ Z=0
  side : W=N ⨯₃ Z

namespace View
variable (p:View Z W N)
include p

lemma unit : W ⬝ᵥ W=1 := by
  rw [p.side,cross_dot_cross,p.line,p.up,p.norm];ring

lemma normal : N ⬝ᵥ W=0 := by rw [p.side,dot_self_cross]
lemma flat : Z ⬝ᵥ W=0 := by rw [p.side,dot_cross_self]
lemma line_ne : Z≠0 := by intro e;have:=p.line;simp [e] at this
lemma up_ne : N≠0 := by intro e;have:=p.up;simp [e] at this
lemma cross : Z ⨯₃ W=N := by
  rw [p.side,cross_cross_eq_smul_sub_smul',p.line,p.norm,one_smul,zero_smul,sub_zero]

lemma horizontal (a:N ⬝ᵥ X=0) : X=(Z ⬝ᵥ X) • Z+(W ⬝ᵥ X) • W := by
  have h:=cross_cross_eq_smul_sub_smul Z W (N ⨯₃ X)
  rw [p.cross,cross_cross_eq_smul_sub_smul',a,p.up,zero_smul,one_smul,
    zero_sub,← p.cross] at h
  simp only [cross_cross_eq_smul_sub_smul] at h
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,p.line,p.flat,p.unit,dotProduct_comm W Z,p.flat] at h
  simp only [smul_eq_mul,mul_zero,mul_one,zero_sub,sub_zero,neg_smul] at h
  rw [←neg_inj,h];abel

lemma coordinates (a:N ⬝ᵥ X=0) : (Z ⬝ᵥ X)^2+(W ⬝ᵥ X)^2=len X^2 := by
  rw [len_sq, p.horizontal a]
  simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    p.line,p.flat,p.unit,dotProduct_comm W Z,smul_eq_mul];ring

end View

end Dune
