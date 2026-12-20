module

public import EqualStep.Metric
public import Survey.Progression

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

def idx (i : Label) : ℝ := i.val

/-- Labels in order, without specifying the speed unit or the boost. -/
def Spaced (u : Row Label ℝ) :=
  ∀ i, u i-u 0=idx i • (u 1-u 0)

structure Step (u : Row Label ℝ) (x : V ℝ) (σ : ℝ) : Prop where
  ne : σ≠0
  unit : x ⬝ᵥ x=1
  step : ∀ i j, u j-u i=(σ*(idx j-idx i)) • x

lemma Spaced.step (w : Spaced u) (h : Apart u) (l : Line x u) (e : x ⬝ᵥ x=1) :
    Step u x (axis u 0 x 1) := by
  have f : u 1-u 0=axis u 0 x 1 • x := by
    simpa only [axis,sub_dotProduct,Beam.angle] using l 1 0
  refine ⟨fun d => h 1 0 (by decide) (sub_eq_zero.mp (by rw [f,d,zero_smul])),e,?_⟩
  intro i j
  rw [← sub_sub_sub_cancel_right (u j) (u i) (u 0),w j,w i,f,←sub_smul,smul_smul,mul_comm]

lemma Step.coord (a : Step u x σ) (i : Label) :
    axis u 0 x i=σ*idx i := by
  rw [axis,a.step,smul_dotProduct,a.unit,smul_eq_mul,mul_one]
  simp [idx]

lemma Step.length (a : Step u x σ) (i j : Label) :
    len (u j-u i)=|σ| * |idx j-idx i| := by
  rw [a.step,len,smul_dotProduct,dotProduct_smul,a.unit,
    smul_eq_mul,smul_eq_mul,mul_one,←sq,root_real,Real.sqrt_sq_eq_abs,abs_mul]

open Survey.Progression in
lemma Step.field (a : Step u x σ) (m : Label→ℝ) (i : Label) :
    force m u i ⬝ᵥ x=σ/|σ|^3*acceleration m i := by
  rw [force,sum_dotProduct,acceleration,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_dotProduct,smul_eq_mul,a.length,a.step,smul_dotProduct,
    smul_eq_mul,a.unit,mul_inv,idx,idx]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

open Survey.Progression in
lemma Step.balance (a : Step u x σ) (g : Firth.CenteredLine m u (-(2*ν))) (i : Label) :
    acceleration m i-acceleration m 0= -(2*ν)*|σ|^3*idx i := by
  have h := congrFun (g.axis_eq 0 x) i
  rw [Pi.smul_apply,smul_eq_mul,a.coord,axis,sub_dotProduct,
    a.field,a.field,←mul_sub] at h
  have nz:=a.ne
  field_simp at h
  linear_combination h

end EqualStep
