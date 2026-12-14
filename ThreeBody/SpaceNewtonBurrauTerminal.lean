module

public import ThreeBody.SpaceNewtonBurrauVectors

/-! # Rational boxes for the two relative vectors and their velocities. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Burrau
open Search Enclosures
variable {L : Law} {δ γ d₀ : ℚ} {B₀ B₁ B₂ : Box} {g : Panel} {gs : List Panel}

lemma q_box (hp : ‖Q - realize terminal.q‖ ≤ (1/10000:ℚ)) :
    Position (pairVec Q) (outVec Q) := by
  have r0 := ray_bounds hp 0
  change |pairVec Q 0 - ((((-306626/100000:ℚ)):ℝ) - (((-220716/100000:ℚ)):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |outVec Q 0 - ((((805330/100000:ℚ)):ℝ) - (1/9)*(4*(((-220716/100000:ℚ)):ℝ) + 5*(((-306626/100000:ℚ)):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at r0
  norm_num [abs_le] at r0
  have r1 := ray_bounds hp 1
  change |pairVec Q 1 - ((((-780493/100000:ℚ)):ℝ) - (((-793476/100000:ℚ)):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |outVec Q 1 - ((((2358789/100000:ℚ)):ℝ) - (1/9)*(4*(((-793476/100000:ℚ)):ℝ) + 5*(((-780493/100000:ℚ)):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at r1
  norm_num [abs_le] at r1
  have r2 := ray_bounds hp 2
  change |pairVec Q 2 - (((0:ℚ):ℝ) - ((0:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |outVec Q 2 - (((0:ℚ):ℝ) - (1/9)*(4*((0:ℚ):ℝ) + 5*((0:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at r2
  norm_num [abs_le] at r2
  constructor
  · constructor <;> linarith only [r0.1.1,r0.1.2]
  · constructor <;> linarith only [r1.1.1,r1.1.2]
  · rw [abs_le]; constructor <;> linarith only [r2.1.1,r2.1.2]
  · constructor <;> linarith only [r0.2.1,r0.2.2]
  · constructor <;> linarith only [r1.2.1,r1.2.2]
  · rw [abs_le]; constructor <;> linarith only [r2.2.1,r2.2.2]

lemma v_box (hp : ‖V - realize terminal.v‖ ≤ (1/10000:ℚ)) :
    Velocity (pairVec V) (outVec V) := by
  have r0 := ray_bounds hp 0
  change |pairVec V 0 - ((((-106918/100000:ℚ)):ℝ) - (((91872/100000:ℚ)):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |outVec V 0 - ((((55701/100000:ℚ)):ℝ) - (1/9)*(4*(((91872/100000:ℚ)):ℝ) + 5*(((-106918/100000:ℚ)):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at r0
  norm_num [abs_le] at r0
  have r1 := ray_bounds hp 1
  change |pairVec V 1 - ((((-24507/100000:ℚ)):ℝ) - (((-93456/100000:ℚ)):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |outVec V 1 - ((((165452/100000:ℚ)):ℝ) - (1/9)*(4*(((-93456/100000:ℚ)):ℝ) + 5*(((-24507/100000:ℚ)):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at r1
  norm_num [abs_le] at r1
  have r2 := ray_bounds hp 2
  change |pairVec V 2 - (((0:ℚ):ℝ) - ((0:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |outVec V 2 - (((0:ℚ):ℝ) - (1/9)*(4*((0:ℚ):ℝ) + 5*((0:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at r2
  norm_num [abs_le] at r2
  constructor
  · constructor <;> linarith only [r0.1.1,r0.1.2]
  · constructor <;> linarith only [r1.1.1,r1.1.2]
  · linarith only [r0.2.1,r0.2.2]
  · linarith only [r1.2.1,r1.2.2]
  · rw [abs_le]; constructor <;> linarith only [r2.2.1,r2.2.2]

end Burrau

end Newton

end ThreeBody.Space
