module

public import ThreeBody.OrbitRadial

/-! # Five finite coordinates for a collision between the two close bodies -/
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

namespace Chart
variable (M : Masses)

/-- In order, the scale ε, the instantaneous scaled gap, the scaled
outer distance, the cosine of the Jacobi angle and the inner angular impulse. -/
abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ
def origin : Point := (0,0,1,0,0)
def ε (p : Point) := p.1
def gap (p : Point) := p.2.1
def distOut (p : Point) := p.2.2.1
def C (p : Point) := p.2.2.2.1
def H (p : Point) := p.2.2.2.2

def state (D : ReleaseData E M) (t : ℝ) : Point :=
  (D.ε,D.ε*D.track.a t,D.rOut t,D.track.C t,D.track.H t)

def side (b : ℝ) (p : Point) :=
  √(distOut p ^ 2 + 2 * b * distOut p * gap p * C p + b ^ 2 * gap p ^ 2)
def A (p : Point) := side (shareL M) p
def B (p : Point) := side (shareR M) p
def sn (p : Point) := √(1-C p ^ 2)
def angularTerm (p : Point) := scaleSpin M * ε p ^ 2 / distOut p ^ 2
def W (p : Point) := outerField M (A M p) (B M p) (distOut p) (gap p) (C p) +
  centrifugal M (ε p) (distOut p) (H p)
def G (p : Point) := gPart M (A M p) (B M p) (distOut p)
def g (p : Point) := G M p * (2 * distOut p * C p + asymmetry M * gap p)
def f (p : Point) := directPart M (A M p) (B M p) - g M p * C p
def slope (p : Point) := G M p * (2 * distOut p) * sn p
def bias (p : Point) := G M p * asymmetry M * sn p

lemma split (p : Point) : g M p * sn p = slope M p * C p + bias M p * gap p := by
  unfold g slope bias
  ring

lemma side_zero (b : ℝ) : side b origin = 1 := by
  simp [side,origin,gap,distOut]

lemma slope_zero : slope M origin = 3 * distant M := by
  rw [slope,G,A,B,side_zero,side_zero]
  norm_num [gPart,kernel,distOut,sn,C,origin]
  ring

lemma left_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    A M (state M D t) = D.ε * left (D.q t) := by
  have h := left_square M (D.first.rank _ ht) D.ε
  have hs := mul_nonneg D.small.le (show 0 ≤ left (D.q t) from norm_nonneg _)
  rw [A,side,← Real.sqrt_sq hs]
  congr 1
  change (D.ε * radius M (D.q t)) ^ 2 +
    2 * shareL M * (D.ε * radius M (D.q t)) * (D.ε * ‖x (D.q t)‖) * cosine M (D.q t) +
      shareL M ^ 2 * (D.ε * ‖x (D.q t)‖) ^ 2 = _
  linear_combination -h

lemma right_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    B M (state M D t) = D.ε * right (D.q t) := by
  have h := right_square M (D.first.rank _ ht) D.ε
  have hs := mul_nonneg D.small.le (show 0 ≤ right (D.q t) from norm_nonneg _)
  rw [B,side,← Real.sqrt_sq hs]
  congr 1
  change (D.ε * radius M (D.q t)) ^ 2 +
    2 * shareR M * (D.ε * radius M (D.q t)) * (D.ε * ‖x (D.q t)‖) * cosine M (D.q t) +
      shareR M ^ 2 * (D.ε * ‖x (D.q t)‖) ^ 2 = _
  linear_combination -h

end Chart

end Far

end ThreeBody.Release
