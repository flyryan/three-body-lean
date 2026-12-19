module

public import Horizon.Compare
public import Horizon.Reverse

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

variable {r w : ℝ → Row ι ℝ} {K B : ℝ}
namespace Separate

lemma contract (s : Separate m I q v u) (t : Separate m I r w u)
    (e : Tendsto (fun t => q t - r t) atTop (𝓝 0))
    (k : 0≤K) (b : 0<B) (l : ∀ y≥B, y∈I)
    (d : ∀ y≥B, ∀ i j, |force m (q y) i j-force m (r y) i j|≤K*‖q y-r y‖/y^3)
    {a : ℝ} (p : 0≤a) (f : ∀ y≥B, ‖q y-r y‖≤a) (y : ℝ) (hy : B≤y) :
    ‖v y-w y‖≤K*a/y^2 ∧ ‖q y-r y‖≤K*a/y := by
  have c (i : ι) (j : Idx) :
      |v y i j-w y i j|≤K*a/y^2 ∧ |q y i j-r y i j|≤K*a/y := by
    refine two_steps (q:=fun x => q x i j-r x i j)
      (v:=fun x => v x i j-w x i j) b (mul_nonneg k p) ?_ ?_ ?_ ?_ y hy
    · intro x hx
      exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (s.run.first x (l x hx)) i) j).fun_sub
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (t.run.first x (l x hx)) i) j)
    · intro x hx
      have h := b.trans_le hx
      refine ⟨_,(hasDerivAt_pi.mp (hasDerivAt_pi.mp (s.run.second x (l x hx)) i) j).fun_sub
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (t.run.second x (l x hx)) i) j),?_⟩
      exact (d x hx i j).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (f x hx) k) (by positivity))
    · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp e i) j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (velocity_limit s t) i) j
  have yp := b.trans_le hy
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs]
    exact (c i j).1
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  exact (c i j).2

/-- Two fully separating solutions with the same limiting velocities and
a position error tending to zero agree throughout the regular interval. -/
theorem same (s : Separate m I q v u) (t : Separate m I r w u)
    (e : Tendsto (fun t => q t - r t) atTop (𝓝 0)) :
    ∀ y ∈ I, q y = r y ∧ v y = w y := by
  obtain ⟨C,k,h⟩ := force_difference s t
  have g := e.norm.eventually (gt_mem_nhds (show ‖(0:Row ι ℝ)‖<1 by simp))
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((h.and s.late).and
    (g.and ((eventually_gt_atTop 0).and (eventually_ge_atTop (2*C)))))
  have l : ∀ y≥B, y∈I := fun y r => (hB y r).1.2
  have d := fun y r => (hB y r).1.1
  obtain ⟨b,c⟩ := (hB B le_rfl).2.2
  have z := shrink (fun y => ‖q y-r y‖) b c (fun _ _ => norm_nonneg _)
    (fun y r => le_of_lt (hB y r).2.1)
    (fun _ x f y r => (contract s t e k b l d x f y r).2)
  have a := contract s t e k b l d (le_refl 0) (fun y r => (z y r).le) B le_rfl
  exact s.run.unique t.run (l B le_rfl) (sub_eq_zero.mp (norm_eq_zero.mp (z B le_rfl)))
    (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using a.1)))

theorem unique {b : Row ι ℝ} (s : Separate m I q v u) (t : Separate m I r w u)
    (e : Gives m q u b) (f : Gives m r u b) :
    ∀ y ∈ I, q y = r y ∧ v y = w y :=
  same s t (difference_limit e f)

end Separate

end Horizon
