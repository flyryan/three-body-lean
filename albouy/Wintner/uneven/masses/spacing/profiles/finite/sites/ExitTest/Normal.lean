module

public import ExitTest.Volume
public import Horizon.Project

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

/-- A normal that works for all velocities and all corrected offsets,
with common translation and boost allowed. -/
def Common (u b : Row ι ℝ) : Prop :=
  ∃ n : V ℝ, n≠0 ∧ (∀ i j, (u i-u j) ⬝ᵥ n=0) ∧
    (∀ i j, (b i-b j) ⬝ᵥ n=0)

lemma fixed_iff (o : ι) (s : Separate m I q v u) (h : Gives m q u b) :
    Plane I q ↔ Common u b := by
  constructor
  · rintro ⟨n,w,r⟩
    have z (i j) := limit_dot ((tendsto_pi_nhds.mp s.limit i).sub
      (tendsto_pi_nhds.mp s.limit j)) n
    have a (i j) : (u i-u j) ⬝ᵥ n=0 := by
      refine tendsto_nhds_unique (z i j) (tendsto_const_nhds.congr' ?_)
      filter_upwards [s.late] with t e
      simp only [atScale,Pi.smul_apply,←smul_sub,smul_dotProduct,r t e,smul_zero]
    have y (i) : u i ⬝ᵥ n=u o ⬝ᵥ n := by
      rw [←sub_eq_zero,←sub_dotProduct,a]
    refine ⟨n,w,a,fun i j => ?_⟩
    rw [sub_dotProduct]
    refine tendsto_nhds_unique ((h.normal_limit y i).sub (h.normal_limit y j))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [s.late] with t e
    simp only [height,sub_sub_sub_cancel_right,←sub_dotProduct,r t e]
  · rintro ⟨n,w,a,hb⟩
    exact s.plane h o n w a hb

end ExitTest
