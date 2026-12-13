module

public import ThreeBody.ObliqueTrack
public import ThreeBody.PairSeries
public import ThreeBody.SpinClearance

/-! # Jacobi angle, signed angular impulse and the scale of the far body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

/-- In this chart the close pair is two and three. Body one is remote.
The inner vector points from two to three. -/
def combined (M : Masses) := M.m₂ + M.m₃
def strength (M : Masses) := M.G * combined M
def distant (M : Masses) := M.G * M.m₁
def baseEnergy (M : Masses) := M.G * M.m₂ * M.m₃
def asymmetry (M : Masses) := (M.m₃-M.m₂) / combined M

lemma combined_pos (M : Masses) : 0 < combined M := add_pos M.h₂ M.h₃
lemma strength_pos (M : Masses) : 0 < strength M := mul_pos M.grav (combined_pos M)
lemma distant_pos (M : Masses) : 0 < distant M := mul_pos M.grav M.h₁
lemma baseEnergy_pos (M : Masses) : 0 < baseEnergy M := mul_pos (mul_pos M.grav M.h₂) M.h₃

def radius (M : Masses) (Q : Bodies E) := ‖y M Q‖ / combined M
def left (Q : Bodies E) := ‖Q.2.1-Q.1‖
def right (Q : Bodies E) := ‖Q.2.2-Q.1‖
def cosine (M : Masses) (Q : Bodies E) := ⟪x Q,y M Q⟫ / (‖x Q‖*‖y M Q‖)
def sine (M : Masses) (Q : Bodies E) := √(area2 (x Q) (y M Q)) / (‖x Q‖*‖y M Q‖)
def inward (Q V : Bodies E) := -⟪x V,x Q⟫/‖x Q‖

lemma inner_pos (hq : triangle Q) : 0 < ‖x Q‖ := by
  by_contra! hn
  have hz : rightGap Q = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  simp [triangle,Variational.independent,hz] at hq

lemma outer_pos (M : Masses) (hq : triangle Q) : 0 < ‖y M Q‖ := by
  by_contra! hn
  have hz : y M Q = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have hp := Axis.positive M hq
  simp [area2,hz] at hp

lemma radius_pos (M : Masses) (hq : triangle Q) : 0 < radius M Q :=
  div_pos (outer_pos M hq) (combined_pos M)

lemma sine_pos (M : Masses) (hq : triangle Q) : 0 < sine M Q :=
  div_pos (sqrt_pos.mpr (Axis.positive M hq)) (mul_pos (inner_pos hq) (outer_pos M hq))

lemma angle (M : Masses) (hq : triangle Q) : cosine M Q ^ 2 + sine M Q ^ 2 = 1 := by
  have ha := inner_pos hq
  have hb := outer_pos M hq
  rw [cosine,sine,div_pow,div_pow,sq_sqrt (Axis.positive M hq).le,area2]
  field_simp
  ring

lemma cosine_bound (M : Masses) (hq : triangle Q) : |cosine M Q| ≤ 1 := by
  have h := angle M hq
  rw [abs_le]
  constructor <;> nlinarith only [h,sq_nonneg (sine M Q)]

lemma zero_sine (M : Masses) (hl : lineup Q) : sine M Q = 0 := by
  have hn := (line_iff _).mp hl
  have hd : (Round.sides Q).det ≤ 0 := le_of_not_gt hn
  have h : area2 (x Q) (y M Q) ≤ 0 := by
    rw [area_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd
  rw [sine,Real.sqrt_eq_zero_of_nonpos h,zero_div]

end Far

end ThreeBody.Release
