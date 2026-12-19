module

public import Horizon.Forces

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

/-- Full, pairwise distinct outgoing velocities. No energy hypothesis or
rate of convergence is part of this condition. -/
structure Separate (m : ι → ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ) (u : Row ι ℝ) : Prop where
  run : Physical m I q v
  late : ∀ᶠ t in atTop, t∈I
  away : Apart u
  limit : Tendsto (atScale q) atTop (𝓝 u)

namespace Separate
variable (s : Separate m I q v u)
include s

lemma tend (i : ι) (k : Idx) :
    Tendsto (fun t => q t i k/t) atTop (𝓝 (u i k)) := by
  simpa only [scaled] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp s.limit i) k

lemma slope_at (i : ι) (k : Idx) :
    Trend (fun t => q t i k) (fun t => v t i k)
      (fun t => force m (atScale q t) i k) (u i k) (force m u i k) := by
  have l := (smooth_force (n:=1) m s.away).continuousAt.tendsto.comp s.limit
  refine ⟨s.late.mono (fun t h => hasDerivAt_pi.mp (hasDerivAt_pi.mp (s.run.first t h) i) k),
    ?_,s.tend i k,tendsto_pi_nhds.mp (tendsto_pi_nhds.mp l i) k⟩
  filter_upwards [s.late,eventually_gt_atTop 0] with t h e
  rw [force_scale q m i k e]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (s.run.second t h) i) k

lemma positions (n : ℕ) : ∀ i k, Known n (fun t => atScale q t i k) (u i k) := by
  induction n with
  | zero =>
    intro i k
    simp only [scaled]
    exact ⟨ready_zero (s.tend i k),(s.slope_at i k).rate⟩
  | succ n ih =>
    intro i k
    have f := known_force m ih s.away i k
    simp only [scaled]
    exact ⟨(s.slope_at i k).step f.quick f.ready,(s.slope_at i k).rate⟩

lemma forces (n : ℕ) (i : ι) (k : Idx) :
    Known n (fun t => force m (atScale q t) i k) (force m u i k) :=
  known_force m (s.positions n) s.away i k

lemma lead (i : ι) (k : Idx) :
    Head (fun t => atScale q t i k) (PowerSeries.C (u i k)-
      PowerSeries.C (force m u i k)*PowerSeries.X) := by
  simp only [scaled]
  exact (s.slope_at i k).head_pos (s.forces 0 i k).quick (fun n => (s.forces n i k).ready)

lemma speed (i : ι) (k : Idx) :
    Head (fun t => v t i k) (PowerSeries.C (u i k)) :=
  (s.slope_at i k).head_vel (fun n => (s.forces n i k).ready)

lemma constant :
    ∃ b : Row ι ℝ, ∀ i k, Tendsto (fun t => q t i k - t*u i k + force m u i k*Real.log t)
      atTop (𝓝 (b i k)) := by
  choose b e using fun i k => (s.slope_at i k).constant (s.forces 0 i k).quick
  exact ⟨b,e⟩

end Separate

end Horizon
