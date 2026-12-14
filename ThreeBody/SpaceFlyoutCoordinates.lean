module

public import ThreeBody.SpaceFlyoutTriple
public import ThreeBody.SpaceFlyoutForever

/-! # Relative coordinates of the second Pythagorean system at the escape check -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton.Pythagoras
open Search Radix

variable {F : ℝ → Triple3} {D : Set ℝ} {Q V : Triple3}

open ThreeBody.Space.Burrau Flyout
open Enclosures

lemma coordinate {d : ℝ} (hp : ‖Q-V‖ ≤ d) (j : Fin 3) :
    |pair Q j-pair V j| ≤ 2*d ∧ |Flyout.offset system Q j-Flyout.offset system V j| ≤ 2*d := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    max_le_iff,max_le_iff] at hp
  have h (u v : E) (h : ‖u-v‖ ≤ d) : -d ≤ u j-v j ∧ u j-v j ≤ d := by
    exact abs_le.mp (show |u j-v j| ≤ d from (PiLp.norm_apply_le (u-v) j).trans h)
  obtain ⟨a,b⟩ := h _ _ hp.1
  obtain ⟨c,e⟩ := h _ _ hp.2.1
  obtain ⟨f,g⟩ := h _ _ hp.2.2
  rw [Flyout.offset_eq, Flyout.offset_eq]
  simp only [pair,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,abs_le]
  norm_num [Flyout.left,Flyout.right,system]
  constructor <;> constructor <;> linarith only [a,b,c,e,f,g]

structure Position (x y : E) : Prop where
  x0 : x 0 ∈ Icc (-231/100:ℝ) (-230/100)
  x1 : x 1 ∈ Icc (1233/100:ℝ) (1235/100)
  x2 : |x 2| ≤ 1/100
  y0 : y 0 ∈ Icc (4143/100:ℝ) (4145/100)
  y1 : y 1 ∈ Icc (4025/100:ℝ) (4026/100)
  y2 : |y 2| ≤ 1/100

structure Velocity (u w : E) : Prop where
  u0 : 26/100 ≤ u 0
  u1 : u 1 ∈ Icc (-55/100:ℝ) (-54/100)
  w0 : 351/100 ≤ w 0
  w1 : 348/100 ≤ w 1
  w2 : |w 2| ≤ 1/100

lemma q_bounds (hp : ‖Q - realize finalBox.q‖ ≤ (1/10000:ℚ)) :
    Position (pair Q) (Flyout.offset system Q) := by
  have h0 := coordinate hp 0
  rw [Flyout.offset_eq system (realize finalBox.q)] at h0
  change |pair Q 0 - (((1186827/100000:ℚ):ℝ) - ((1417660/100000:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |Flyout.offset system Q 0 - (((5440551/100000:ℚ):ℝ) - (77/(77+85)*((1417660/100000:ℚ):ℝ) + 85/(77+85)*((1186827/100000:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at h0
  norm_num [abs_le] at h0
  have h1 := coordinate hp 1
  rw [Flyout.offset_eq system (realize finalBox.q)] at h1
  change |pair Q 1 - (((1254617/100000:ℚ):ℝ) - ((20695/100000:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |Flyout.offset system Q 1 - (((4693445/100000:ℚ):ℝ) - (77/(77+85)*((20695/100000:ℚ):ℝ) + 85/(77+85)*((1254617/100000:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at h1
  norm_num [abs_le] at h1
  have h2 := coordinate hp 2
  rw [Flyout.offset_eq system (realize finalBox.q)] at h2
  change |pair Q 2 - (((0:ℚ):ℝ) - ((0:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |Flyout.offset system Q 2 - (((0:ℚ):ℝ) - (77/(77+85)*((0:ℚ):ℝ) + 85/(77+85)*((0:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at h2
  norm_num [abs_le] at h2
  constructor
  · constructor <;> linarith only [h0.1.1,h0.1.2]
  · constructor <;> linarith only [h1.1.1,h1.1.2]
  · rw [abs_le]; constructor <;> linarith only [h2.1.1,h2.1.2]
  · constructor <;> linarith only [h0.2.1,h0.2.2]
  · constructor <;> linarith only [h1.2.1,h1.2.2]
  · rw [abs_le]; constructor <;> linarith only [h2.2.1,h2.2.2]

lemma v_bounds (hp : ‖V - realize finalBox.v‖ ≤ (1/10000:ℚ)) :
    Velocity (pair V) (Flyout.offset system V) := by
  have h0 := coordinate hp 0
  rw [Flyout.offset_eq system (realize finalBox.v)] at h0
  change |pair V 0 - (((-51560/100000:ℚ):ℝ) - ((-77634/100000:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |Flyout.offset system V 0 - (((287789/100000:ℚ):ℝ) - (77/(77+85)*((-77634/100000:ℚ):ℝ) + 85/(77+85)*((-51560/100000:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at h0
  norm_num [abs_le] at h0
  have h1 := coordinate hp 1
  rw [Flyout.offset_eq system (realize finalBox.v)] at h1
  change |pair V 1 - (((-89291/100000:ℚ):ℝ) - ((-34605/100000:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |Flyout.offset system V 1 - (((284841/100000:ℚ):ℝ) - (77/(77+85)*((-34605/100000:ℚ):ℝ) + 85/(77+85)*((-89291/100000:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at h1
  norm_num [abs_le] at h1
  have h2 := coordinate hp 2
  rw [Flyout.offset_eq system (realize finalBox.v)] at h2
  change |pair V 2 - (((0:ℚ):ℝ) - ((0:ℚ):ℝ))| ≤ 2* (((1/10000:ℚ)):ℝ) ∧
    |Flyout.offset system V 2 - (((0:ℚ):ℝ) - (77/(77+85)*((0:ℚ):ℝ) + 85/(77+85)*((0:ℚ):ℝ)))| ≤ 2* (((1/10000:ℚ)):ℝ) at h2
  norm_num [abs_le] at h2
  constructor
  · linarith only [h0.1.1,h0.1.2]
  · constructor <;> linarith only [h1.1.1,h1.1.2]
  · linarith only [h0.2.1,h0.2.2]
  · linarith only [h1.2.1,h1.2.2]
  · rw [abs_le]; constructor <;> linarith only [h2.2.1,h2.2.2]

end Newton.Pythagoras

end ThreeBody.Space
