module

public import Dune.View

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
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
structure Photo (Z W N X Y:V ℝ) : Prop extends View Z W N where
  apex : X ⨯₃ Y≠0
  cover : X ⨯₃ Y=len (X ⨯₃ Y) • N

theorem photograph (a:X ⨯₃ Y≠0) (h:(X ⨯₃ Y) ⬝ᵥ Z=0) (u:Z ⬝ᵥ Z=1) :
    ∃ W N,Photo Z W N X Y := by
  have j:=(len_pos a).ne'
  let M:=X ⨯₃ Y
  let N:=(len M)⁻¹ • M
  refine ⟨N ⨯₃ Z,N,⟨u,?_,?_,rfl⟩,a,?_⟩
  · unfold N M
    rw [smul_dotProduct,dotProduct_smul,←len_sq,smul_eq_mul,smul_eq_mul]
    field_simp
  · unfold N M
    rw [smul_dotProduct,h,smul_zero]
  · exact (smul_inv_smul₀ j _).symm

namespace Photo
variable (p:Photo Z W N X Y)
include p

lemma one : N ⬝ᵥ X=0 := by
  apply (mul_eq_zero.mp (show len (X ⨯₃ Y)*(N ⬝ᵥ X)=0 from ?_)).resolve_left
    (len_pos p.apex).ne'
  rw [←smul_eq_mul,←smul_dotProduct,←p.cover,dotProduct_comm,dot_self_cross]

lemma two : N ⬝ᵥ Y=0 := by
  apply (mul_eq_zero.mp (show len (X ⨯₃ Y)*(N ⬝ᵥ Y)=0 from ?_)).resolve_left
    (len_pos p.apex).ne'
  rw [←smul_eq_mul,←smul_dotProduct,←p.cover,dotProduct_comm,dot_cross_self]

lemma base : (Z ⬝ᵥ X)*(W ⬝ᵥ Y)-(W ⬝ᵥ X)*(Z ⬝ᵥ Y)≠0 := by
  rw [mul_comm (W ⬝ᵥ X),←cross_dot_cross,p.toView.cross,p.cover,dotProduct_smul,
    p.up,smul_eq_mul,mul_one]
  exact (len_pos p.apex).ne'

lemma first_ne : X≠0 := by intro h;apply p.apex;rw [h,map_zero];rfl
lemma last_ne : Y≠0 := by intro h;apply p.apex;rw [h,map_zero]
lemma end_ne : Y-X≠0 := by intro h;apply p.apex;rw [sub_eq_zero.mp h,cross_self]

lemma coasts (u:Z ⨯₃ fit X Y Z P Q=0) :
    (W ⬝ᵥ Y)*(W ⬝ᵥ P)=(W ⬝ᵥ X)*(W ⬝ᵥ Q) := by
  obtain ⟨k,d⟩:=parallel p.toView.line_ne u
  have g:=congrArg (fun R=>W ⬝ᵥ R) d
  dsimp only [fit] at g
  rw [dotProduct_smul,dotProduct_smul,dotProduct_comm W Z,p.toView.flat,smul_zero,
    smul_eq_mul] at g
  have b:=(mul_eq_zero.mp g).resolve_left (inv_ne_zero (dot_pos p.apex).ne')
  have j:(X ⨯₃ Y) ⨯₃ Z=len (X ⨯₃ Y) • W:=by
    conv_lhs => rw [p.cover,map_smul]
    rw [p.side];rfl
  rw [j,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_comm X W,dotProduct_comm Y W] at b
  simp only [smul_eq_mul] at b
  apply mul_left_cancel₀ (len_pos p.apex).ne'
  linarith

end Photo

end Dune
