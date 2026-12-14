module

public import ThreeBody.SpaceNewtonBurrauWalk

/-! # Physical Jacobi data of the escaping mass and the remaining pair. -/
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

def pairVec (q : Triple3) : E := q.2.2 - q.2.1
def outVec (q : Triple3) : E := q.1 - (1/9:ℝ) • ((4:ℝ) • q.2.1 + (5:ℝ) • q.2.2)

def Exit (q v : Triple3) : Prop :=
  0 < ‖pairVec q‖ ∧ ‖pairVec q‖ < 2 ∧ 32 ≤ ‖outVec q‖ ∧
  2*‖outVec q‖ ≤ ⟪outVec q,outVec v⟫ ∧
  1/4 ≤ |pairVec q 0*pairVec v 1 - pairVec q 1*pairVec v 0|

lemma ray_bounds (hp : ‖P-Q‖ ≤ d) (j : Fin 3) :
    |pairVec P j-pairVec Q j| ≤ 2*d ∧ |outVec P j-outVec Q j| ≤ 2*d := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff,max_le_iff] at hp
  have h (u v : E) (h : ‖u-v‖ ≤ d) : -d ≤ u j-v j ∧ u j-v j ≤ d := by
    exact abs_le.mp (show |u j-v j| ≤ d from (PiLp.norm_apply_le (u-v) j).trans h)
  obtain ⟨a,b⟩ := h _ _ hp.1
  obtain ⟨c,e⟩ := h _ _ hp.2.1
  obtain ⟨f,g⟩ := h _ _ hp.2.2
  simp only [pairVec,outVec,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,abs_le]
  constructor <;> constructor <;> linarith only [a,b,c,e,f,g]

structure Position (x y : E) : Prop where
  x0 : x 0 ∈ Icc (-87/100:ℝ) (-85/100)
  x1 : x 1 ∈ Icc (12/100:ℝ) (14/100)
  x2 : |x 2| ≤ 1/100
  y0 : y 0 ∈ Icc (10:ℝ) 11
  y1 : y 1 ∈ Icc (31:ℝ) 32
  y2 : |y 2| ≤ 1

structure Velocity (u v : E) : Prop where
  u0 : u 0 ∈ Icc (-2:ℝ) (-198/100)
  u1 : u 1 ∈ Icc (68/100:ℝ) (70/100)
  v0 : 7/10 ≤ v 0
  v1 : 21/10 ≤ v 1
  v2 : |v 2| ≤ 1

end Burrau

end Newton

end ThreeBody.Space
