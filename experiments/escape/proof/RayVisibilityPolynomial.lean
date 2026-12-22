import RayCenterFinal

/-! A nonzero double pole prevents eventual zeros, even when the first several terms at infinity cancel. -/
namespace Three.RayVisibility
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} {P Q K : ℝ}

open Polynomial

lemma avoids (p : ℝ[X]) (k : p≠0) : ∀ᶠ t : ℝ in atTop, p.eval t≠0 := by
  classical
  obtain ⟨d,h⟩:=p.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [eventually_gt_atTop d] with t j
  intro r
  have a : t∈p.roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots k).mpr r)
  exact (not_le.mpr j) (h a)

lemma read_poles (w : PoleTriangle.Clock a u c x y) (k : P≠0 ∨ Q≠0) (K : ℝ) :
    ∀ᶠ s : ℝ in atTop, P/(s+a)^2 + Q/(s+u)^2 + K/(s+c)^2 ≠ 0 := by
  let F : ℝ[X] := C P*(Polynomial.X+C u)^2*(Polynomial.X+C c)^2 +
    C Q*(Polynomial.X+C a)^2*(Polynomial.X+C c)^2 +
    C K*(Polynomial.X+C a)^2*(Polynomial.X+C u)^2
  have ev (t : ℝ) : F.eval t =
      P*(t+u)^2*(t+c)^2+Q*(t+a)^2*(t+c)^2+K*(t+a)^2*(t+u)^2 := by
    simp only [F,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  have nz : F≠0 := by
    intro r
    rcases k with f | f
    · have j:=ev (-a)
      rw [r,eval_zero,neg_add_cancel] at j
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero] at j
      exact (mul_ne_zero (mul_ne_zero f (pow_ne_zero 2 (by rw [add_comm,←sub_eq_add_neg];exact sub_ne_zero.mpr w.diff)))
        (pow_ne_zero 2 (by rw [add_comm,←sub_eq_add_neg];exact sub_ne_zero.mpr w.ac.symm))) j.symm
    · have j:=ev (-u)
      rw [r,eval_zero,neg_add_cancel] at j
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,zero_add] at j
      exact (mul_ne_zero (mul_ne_zero f (pow_ne_zero 2 (by rw [add_comm,←sub_eq_add_neg];exact sub_ne_zero.mpr w.diff.symm)))
        (pow_ne_zero 2 (by rw [add_comm,←sub_eq_add_neg];exact sub_ne_zero.mpr w.cb))) j.symm
  filter_upwards [avoids F nz,late a u c] with t q z
  obtain ⟨i,j,l⟩:=z
  intro r
  apply q
  rw [ev]
  field_simp at r
  linear_combination r

end
end Three.RayVisibility
