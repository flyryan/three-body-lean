module

public import Ridge.Shape

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
variable {m : Label → ℝ} {u b : Row Label ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row Label ℝ}
open Beam Finset
open scoped Classical
open Sail

open Outbound
namespace Shape


def table : Label → Label → ℝ := ![![0,14,13,15],![14,0,15,13],![13,15,0,4],![15,13,4,0]]

set_option maxHeartbeats 700000 in
lemma separation (i j : Label) : len (U j-U i)=table i j := by
  rw [len,root_real,Real.sqrt_eq_iff_mul_self_eq] <;>
    fin_cases i <;> fin_cases j <;> norm_num [U,table,Matrix.vec3_dotProduct]

set_option maxHeartbeats 700000 in
lemma acceleration (m : Label→ℝ) (d : m 0=m 1) (h : m 2=m 3) :
    tri (row U Outbound.Example.X) (row U Outbound.Example.Y)
      (row (force m U) Outbound.Example.X) =
    4823864/13456625 * m 0 - 5636821/274625 * m 2 := by
  have w (z : Row Label ℝ) :
      tri (row U Outbound.Example.X) (row U Outbound.Example.Y)
        (row z Outbound.Example.X) =
        48*(z 1 0-z 0 0)-168*(z 3 0-z 2 0) := by
    norm_num [tri,cross_apply,Matrix.vec3_dotProduct,row_entry',Outbound.Example.X,
      Outbound.Example.Y,U,Matrix.vecHead,Matrix.vecTail]
    ring
  rw [w]
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,separation]
  norm_num [U,table,Fin.sum_univ_succ,←d,←h]
  ring

lemma changes (p : ∀ i,0<m i) (a : m 0=m 1) (b : m 2=m 3) (r : m 0≤m 2) :
    Changes m U := by
  refine ⟨Outbound.Example.X,Outbound.Example.Y,?_⟩
  rw [acceleration m a b]
  linarith [p 0]

end Shape

end Ridge
