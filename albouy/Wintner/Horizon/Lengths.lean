module

public import Horizon.Poles

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

lemma normalized {f : ℝ → ℝ} {g : Profile} (h : Head f (poly g)) :
    Branch g (denom g) (invr g) ∧ Head (fun t => (√(f t))⁻¹) (invr g) := by
  have e : Tendsto f atTop (𝓝 1) := by
    simpa [poly] using h.lim
  have z : 0<(1:ℝ) := zero_lt_one
  have l : Tendsto (fun t => √(f t)) atTop (𝓝 1) := by simpa using e.sqrt
  obtain ⟨d,a⟩ := Head.exists_head (f:=fun t => √(f t)) (fun n => (h.full n).root e z)
  obtain ⟨r,b⟩ := Head.exists_head (f:=fun t => (√(f t))⁻¹)
    (fun n => (a.full n).inverse l z.ne')
  have br : Branch g d r := by
    refine ⟨?_,tendsto_nhds_unique a.lim l,?_⟩
    · exact ((a.pow 2).congr (g:=f) ((e.eventually (lt_mem_nhds z)).mono fun t p =>
        Real.sq_sqrt (le_of_lt p))).unique h
    · have k := ((a.mul b).congr (g:=fun _ => 1) ((l.eventually_ne z.ne').mono
        (fun _ p => mul_inv_cancel₀ p))).unique (head_const 1)
      simpa using k
  exact ⟨br.actual,by rw [br.chosen];exact b⟩

lemma profile_zero : Branch (0:Profile) (denom 0) (invr 0) :=
  Branch.actual (d:=1) (r:=1) (by constructor <;> simp [poly])

lemma norm_branch {q : ℝ → V ℝ} {x a : V ℝ} (h : Leads q (ribbon x a))
    (w : x≠0) :
    Branch (profile x a) (denom (profile x a)) (invr (profile x a)) ∧
    Head (fun t => (len (q t))⁻¹) (pc (len x)⁻¹ * invr (profile x a)) := by
  have d := (head_const (x ⬝ᵥ x)⁻¹).mul (h.dot h)
  rw [ribbon_dot w,←mul_assoc,←map_mul,inv_mul_cancel₀ (dot_pos w).ne',map_one,one_mul] at d
  obtain ⟨a,b⟩ := normalized d
  refine ⟨a,((head_const (len x)⁻¹).mul b).congr (Eventually.of_forall fun t => ?_)⟩
  simp only [len,root_real,Real.sqrt_mul (inv_nonneg.mpr (dot_pos w).le),Real.sqrt_inv,
    mul_inv_rev,inv_inv]
  have nz := (Real.sqrt_pos.mpr (dot_pos w)).ne'
  rw [mul_comm (√(q t ⬝ᵥ q t))⁻¹,←mul_assoc,inv_mul_cancel₀ nz,one_mul]

end Horizon
