module

public import Tilt.LocalTime
public import Mathlib.Analysis.Calculus.MeanValue

/-! Center of mass and intrinsic angular momentum, in physical time. -/
@[expose] public section
noncomputable section
namespace Tilt
open Filter Set Topology
open scoped Matrix

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {u t : ℝ} {x : Q ℝ}

theorem aggregate_deriv (M : System) (h : HasDerivAt q x u) :
    HasDerivAt (fun s => M.aggregate (q s)) (M.aggregate x) u := by
  have d (i) := (hasDerivAt_pi.mp h i).const_smul (M.mass i:ℝ)
  simp only [System.aggregate,Fin.sum_univ_three]
  exact ((d 0).add (d 1)).add (d 2)

theorem centered_deriv (M : System) (h : HasDerivAt q x u) :
    HasDerivAt (fun s => M.centered (q s)) (M.centered x) u :=
  hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp h i).sub
    ((aggregate_deriv M h).const_smul ((M.total:ℝ)⁻¹))

theorem cross_deriv {f g : ℝ → V ℝ} {a b : V ℝ}
    (c : HasDerivAt f a u) (d : HasDerivAt g b u) :
    HasDerivAt (fun s => f s ⨯₃ g s) (a ⨯₃ g u + f u ⨯₃ b) u := by
  apply hasDerivAt_pi.mpr
  intro i
  have h (j k) := (hasDerivAt_pi.mp c j).mul (hasDerivAt_pi.mp d k)
  have pair (j k) : HasDerivAt (fun s => f s j*g s k - f s k*g s j)
      (a j*g u k-a k*g u j+(f u j*b k-f u k*b j)) u := by
    convert (h j k).sub (h k j) using 1
    ring
  fin_cases i
  · exact pair 1 2
  · exact pair 2 0
  · exact pair 0 1

namespace Physical
variable (p : Physical M I q v)
include p

theorem centered : Physical M I (fun s => M.centered (q s)) (fun s => M.centered (v s)) := by
  refine ⟨p.open_time,p.interval,fun _ h => M.apart_centered (p.apart _ h),
    fun _ h => centered_deriv M (p.first _ h),?_⟩
  intro s h
  have f : M.centered (M.accel (q s)) = M.accel (M.centered (q s)) := by
    rw [M.accel_centered]
    ext i
    simp [System.centered,System.center,M.net]
  rw [← f]
  exact centered_deriv M (p.second _ h)

theorem spin_deriv (h : u ∈ I) :
    HasDerivAt (fun s => M.spin (q s) (v s)) 0 u := by
  have g : HasDerivAt (fun s i => (q s i) ⨯₃ (v s i))
      (fun i => q u i ⨯₃ M.accel (q u) i) u := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [cross_self,zero_add] using
      cross_deriv (hasDerivAt_pi.mp (p.first u h) i) (hasDerivAt_pi.mp (p.second u h) i)
  rw [← M.torque (q u)]
  exact aggregate_deriv M g

theorem conserved (hu : u ∈ I) (ht : t ∈ I) :
    M.angular (q t) (v t) = M.angular (q u) (v u) :=
  p.open_time.is_const_of_deriv_eq_zero (f:=fun s => M.angular (q s) (v s)) p.interval
    (fun _ h => (p.centered.spin_deriv h).differentiableAt.differentiableWithinAt)
    (fun _ h => (p.centered.spin_deriv h).deriv) ht hu

end Physical
end Tilt
