import RayVisibilityPolynomial

/-! Recover the transverse velocity response with the full mass weights. -/
namespace Three.RayVisibility
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} {P Q K : ℝ}

def dbl (m : Data) (x y g : ℝ) (p : Edge → ℝ) (i : Edge) :=
  g * RayFrame.weight m x y i * p i / (2*gaps x y i^3)

lemma evaluate (k : RayFrame.On e (gaps x y) H v q) (m : Data) (g : ℝ)
    (h : n ⋆₃ e=0) (b : Point) :
    difference n x y (DU m v g q b) =
      tri fun i=> dbl m x y g (RayFrame.pos n b) i / H i^2 := by
  have j (i : Edge) :
      difference n x y (act m v g i (diff v q i b)) =
      dbl m x y g (RayFrame.pos n b) i / H i^2 := by
    rw [RayFrame.change k,(k i).normal h,dbl,RayFrame.pos]
    ring
  simp only [DU,tri,LinearMap.add_apply,LinearMap.comp_apply,map_add,j]

lemma first_two (m : Data) (hx : 0<x) (hy : 0<y) (hg : g≠0)
    (k : p .x ≠ 0 ∨ p .y ≠ 0) :
    dbl m x y g p .x≠0 ∨ dbl m x y g p .y≠0 := by
  have a:=m.h₁
  have b:=m.h₂
  have c:=m.h₃
  rcases k with k | k
  · left
    have i : 0 < RayFrame.weight m x y .x := by
      simp only [RayFrame.weight,entries,coupling,Data.leftMass,Data.rightMass,neg_neg]
      rw [mul_neg,sub_neg_eq_add]
      positivity
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hg i.ne') k) (by simp only [gaps,cols];positivity)
  · right
    have i : RayFrame.weight m x y .y < 0 := by
      simp only [RayFrame.weight,entries,coupling,Data.leftMass,Data.rightMass,neg_neg]
      exact sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg hy (neg_neg_of_pos c)) (mul_pos hx (add_pos b c)))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hg i.ne) k) (by simp only [gaps,cols];positivity)

end
end Three.RayVisibility
