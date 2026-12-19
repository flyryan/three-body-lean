module

public import Horizon.Symmetric
public import Horizon.Normal
public import Four.Launch

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

variable {b : Row ι ℝ} {n : V ℝ} {s : ℝ}

def height (q : ℝ → Row ι ℝ) (n : V ℝ) (s : ℝ) (i : ι) (t : ℝ) :=
  q t i ⬝ᵥ n - t*s

def vert (v : ℝ → Row ι ℝ) (n : V ℝ) (s : ℝ) (i : ι) (t : ℝ) :=
  v t i ⬝ᵥ n - s

def tide (m : ι → ℝ) (q : ℝ → Row ι ℝ) (n : V ℝ) (s : ℝ) (i : ι) (t : ℝ) :=
  ∑ j, (m j * (len (atScale q t j-atScale q t i))⁻¹^3) * (height q n s j t-height q n s i t)

lemma along_force (a : ∀ i, u i ⬝ᵥ n=s) (m : ι → ℝ) (i) :
    force m u i ⬝ᵥ n=0 := by
  simp [force,sum_dotProduct,smul_dotProduct,sub_dotProduct,a]

lemma vertical_force (m : ι → ℝ) (q : ℝ → Row ι ℝ) (n : V ℝ) (s : ℝ) (i : ι)
    {t : ℝ} (e : 0<t) :
    tide m q n s i t/t^2/t=force m (q t) i ⬝ᵥ n := by
  simp only [force,sum_dotProduct,smul_dotProduct,tide,Finset.sum_div,height,sub_sub_sub_cancel_right,
    sub_dotProduct,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) from
    (smul_sub t⁻¹ (q t j) (q t i)).symm,norm_scale _ (inv_pos.mpr e),mul_inv_rev,inv_inv]
  field_simp

omit [Fintype ι] in
lemma limit_dot {f : ℝ → V ℝ} {x : V ℝ} (a : Tendsto f atTop (𝓝 x)) (n : V ℝ) :
    Tendsto (fun t => f t ⬝ᵥ n) atTop (𝓝 (x ⬝ᵥ n)) := by
  have z (i) := (tendsto_pi_nhds.mp a i).mul_const (n i)
  simp only [Matrix.vec3_dotProduct]
  exact ((z 0).add (z 1)).add (z 2)

lemma Separate.speeds (r : Separate m I q v u) : Tendsto v atTop (𝓝 u) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (r.slope_at i j).limit.1

lemma Gives.normal_limit (l : Gives m q u b) (a : ∀ i, u i ⬝ᵥ n=s) (i : ι) :
    Tendsto (height q n s i) atTop (𝓝 (b i ⬝ᵥ n)) := by
  refine (limit_dot (tendsto_pi_nhds.mp l.tend i) n).congr' ?_
  filter_upwards with t
  simp [corrected,add_dotProduct,sub_dotProduct,smul_dotProduct,a,along_force a,height]

lemma Separate.normal (r : Separate m I q v u) (l : Gives m q u b)
    (a : ∀ i, u i ⬝ᵥ n=s) (i : ι) :
    Normal (height q n s i) (vert v n s i) (tide m q n s i) (b i ⬝ᵥ n) := by
  refine ⟨?_,?_,l.normal_limit a i,?_⟩
  · filter_upwards [r.late] with t e
    unfold height vert
    simpa only [one_mul] using (Four.dot_deriv (hasDerivAt_pi.mp (r.run.first _ e) i) n).fun_sub
      ((hasDerivAt_id' t).mul_const s)
  · filter_upwards [r.late,eventually_gt_atTop 0] with t e k
    rw [vertical_force m q n s i k]
    exact (Four.dot_deriv (hasDerivAt_pi.mp (r.run.second _ e) i) n).sub_const s
  unfold vert
  simpa only [a,sub_self] using (limit_dot (tendsto_pi_nhds.mp r.speeds i) n).sub_const s

end Horizon
