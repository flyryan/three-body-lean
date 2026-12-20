module

public import Strait.Reads

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

def axis (u : Row ι ℝ) (o : ι) (x : V ℝ) (i : ι) := (u i-u o) ⬝ᵥ x
def view (q v : ℝ→Row ι ℝ) (t : ℝ) (o : ι) (x : V ℝ) (i : ι) (r : ℝ) :=
  q r i ⬝ᵥ x - q t o ⬝ᵥ x - (r-t)*(v t o ⬝ᵥ x)
def viewRate (v : ℝ→Row ι ℝ) (t : ℝ) (o : ι) (x : V ℝ) (i : ι) (r : ℝ) :=
  v r i ⬝ᵥ x - v t o ⬝ᵥ x
def column (q v : ℝ→Row ι ℝ) (t : ℝ) (o : ι) (x : V ℝ) :=
  fun i => jet t (view q v t o x i)

omit [Fintype ι] in
lemma axis_diff (u : Row ι ℝ) (o : ι) (x : V ℝ) (i j : ι) :
    axis u o x j - axis u o x i = (u j-u i) ⬝ᵥ x := by
  simp only [axis,sub_dotProduct]
  ring

omit [Fintype ι] in
lemma view_diff (q v : ℝ→Row ι ℝ) (t : ℝ) (o : ι) (x : V ℝ) (i j : ι) (r : ℝ) :
    view q v t o x j r - view q v t o x i r = (q r j-q r i) ⬝ᵥ x := by
  simp only [view,sub_dotProduct]
  ring

omit [Fintype ι] in
lemma column_origin (q v : ℝ→Row ι ℝ) (t : ℝ) (o : ι) (x : V ℝ) :
    row (column q v t o x) 0=axis (q t) o x := by
  funext i
  simp [row,column,head_jet,axis,view,sub_dotProduct]

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀

lemma view_d (t : ℝ) (o : ι) (x : V ℝ) (i : ι) (hr : r∈I) :
    HasDerivAt (view q v t o x i) (viewRate v t o x i r) r := by
  have a := (Four.dot_deriv (hasDerivAt_pi.mp (s₀.first r hr) i) x).sub_const (q t o ⬝ᵥ x)
  have b := a.sub (((hasDerivAt_id' r).sub_const t).mul_const (v t o ⬝ᵥ x))
  rw [one_mul] at b
  exact b

lemma viewRate_d (t : ℝ) (o : ι) (x : V ℝ) (i : ι) (hr : r∈I) :
    HasDerivAt (viewRate v t o x i) (force m (q r) i ⬝ᵥ x) r :=
  (Four.dot_deriv (hasDerivAt_pi.mp (s₀.second r hr) i) x).sub_const _

include h₀

lemma view_read (o : ι) (x : V ℝ) (i : ι) :
    Reads t (view q v t o x i) (column q v t o x i) := by
  refine ⟨?_,rfl⟩
  apply (s₀.open_time.eventually_mem h₀).mono
  intro u hu
  have p := (s₀.smooth hu).1
  change ContDiffAt ℝ ∞ (fun r=>q r i ⬝ᵥ x - q t o ⬝ᵥ x - (r-t)*(v t o ⬝ᵥ x)) u
  simp only [Matrix.vec3_dotProduct]
  fun_prop

lemma column_next (o : ι) (x : V ℝ) : row (column q v t o x) 1=axis (v t) o x := by
  funext i
  have e := congrArg (atₚ 0) ((view_read s₀ h₀ o x i).rate
    ((s₀.open_time.eventually_mem h₀).mono fun _ w => view_d s₀ t o x i w))
  simp only [row,axis,sub_dotProduct]
  simpa only [head_jet,viewRate,PowerSeries.coeff_derivative,Nat.cast_zero,zero_add,mul_one]
    using e.symm

lemma column_d2 (o : ι) (x : V ℝ) (i : ι) :
    δ (δ (column q v t o x i))=jet t (fun r=>force m (q r) i ⬝ᵥ x) := by
  have h := s₀.open_time.eventually_mem h₀
  rw [←(view_read s₀ h₀ o x i).rate (h.mono fun _ w => view_d s₀ t o x i w),jet_d]
  exact jet_eq (h.mono fun r w => (viewRate_d s₀ t o x i w).deriv)

end Strait
