module

public import EqualStep.Attract
public import LineGuard.Point

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
def sites {K : Type} [Zero K] [OfNat K 2] (v w : K) : Label → K := ![0,2,v,w]

def pull (a b : ℝ) (m : Label → ℝ) (i : Label) :=
  ∑ j, (m j * (|sites a b j-sites a b i|)⁻¹^3) * (sites a b j-sites a b i)

def InOrder (u : Row Label ℝ) (a b : ℝ) :=
  ∀ i, u i-u 0=(sites a b i/2) • (u 1-u 0)

lemma InOrder.straight (w : InOrder u j₂ j₃) (d : Apart u) : Straight u := by
  refine ⟨u 1-u 0,sub_ne_zero.mpr (d 1 0 (by decide)),fun i j =>
    ⟨sites j₂ j₃ i/2-sites j₂ j₃ j/2,?_⟩⟩
  rw [← sub_sub_sub_cancel_right (u i) (u j) (u 0),w i,w j,sub_smul]

structure Graded (u : Row Label ℝ) (x : V ℝ) (σ j₂ j₃ : ℝ) : Prop where
  ne : σ≠0
  unit : x ⬝ᵥ x=1
  step : ∀ i j, u j-u i=(σ*(sites j₂ j₃ j-sites j₂ j₃ i)) • x

lemma InOrder.frame (w : InOrder u j₂ j₃) (h : Apart u) (l : Line x u) (e : x ⬝ᵥ x=1) :
    Graded u x (axis u 0 x 1 / 2) j₂ j₃ := by
  have f : u 1-u 0=axis u 0 x 1 • x := by
    simpa only [axis,sub_dotProduct,Beam.angle] using l 1 0
  have hs : axis u 0 x 1 ≠ 0 := fun d => h 1 0 (by decide) (sub_eq_zero.mp (by rw [f,d,zero_smul]))
  refine ⟨div_ne_zero hs (by norm_num),e,?_⟩
  intro i j
  rw [← sub_sub_sub_cancel_right (u j) (u i) (u 0),w j,w i,f,←sub_smul,smul_smul]
  congr 1
  ring

lemma Graded.coord (a : Graded u x σ j₂ j₃) (i : Label) :
    axis u 0 x i=σ*sites j₂ j₃ i := by
  rw [axis,a.step,smul_dotProduct,a.unit,smul_eq_mul,mul_one]
  simp [sites]

lemma Graded.length (a : Graded u x σ j₂ j₃) (i j : Label) :
    len (u j-u i)=|σ| * |sites j₂ j₃ j-sites j₂ j₃ i| := by
  rw [a.step,len,smul_dotProduct,dotProduct_smul,a.unit,
    smul_eq_mul,smul_eq_mul,mul_one,←sq,root_real,Real.sqrt_sq_eq_abs,abs_mul]

lemma Graded.field (a : Graded u x σ j₂ j₃) (m : Label→ℝ) (i : Label) :
    force m u i ⬝ᵥ x=σ/|σ|^3*pull j₂ j₃ m i := by
  rw [force,sum_dotProduct,pull,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_dotProduct,smul_eq_mul,a.length,a.step,smul_dotProduct,
    smul_eq_mul,a.unit,mul_inv]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

lemma Graded.balance (a : Graded u x σ j₂ j₃) (g : Firth.CenteredLine m u (-(2*ν))) (i : Label) :
    pull j₂ j₃ m i-pull j₂ j₃ m 0= -(2*ν)*|σ|^3*sites j₂ j₃ i := by
  have h := congrFun (g.axis_eq 0 x) i
  rw [Pi.smul_apply,smul_eq_mul,a.coord,axis,sub_dotProduct,
    a.field,a.field,←mul_sub] at h
  have nz:=a.ne
  field_simp at h
  linear_combination h

end LineGuard
