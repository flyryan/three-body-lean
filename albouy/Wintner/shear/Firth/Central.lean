module

public import Firth.Division

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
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

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}

def CenteredLine (m : ι→ℝ) (u : Row ι ℝ) (μ : ℝ) : Prop :=
  ∀ i j, force m u j-force m u i = μ • (u j-u i)

variable {μ : ℝ}

lemma CenteredLine.axis_eq (h : CenteredLine m u μ) (o : ι) (x : V ℝ) :
    axis (force m u) o x = μ • axis u o x := by
  funext i
  simp only [axis,h o i,smul_dotProduct,Pi.smul_apply]

lemma CenteredLine.first (h : CenteredLine m u μ) (l : Gives m q u b)
    (p : Image (atScale q) o x pp) (s : ℝ) :
    row (pp s) 1 = fun i => axis b o x i - μ*axis u o x i*s := by
  rw [leading l p,h.axis_eq]
  rfl

lemma settle (h : Normal f₁ f₂ f₃ r) (w : Tendsto f₃ atTop (𝓝 s)) :
    Gain 1 (fun t => f₁ t-r) (s/2) := by
  have y : Gain (1+2) (fun t => f₃ t/t^2/t) s := by
    refine w.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    norm_num;field_simp
  have k := y.twice one_pos (f₁:=fun t => f₁ t-r) (h.pos.mono fun _ e=>e.sub_const r)
    h.vel (by simpa using h.start.sub_const r) h.stop
  norm_num at k
  exact k

variable (h : Separate m I q v u) (l : Gives m q u b)
include h l

lemma tide_axis (a : ∀ i,u i ⬝ᵥ z = r) (d : axis b o z=γ • axis u o x) (i : ι) :
    Tendsto (tide m q z r i) atTop (𝓝 (γ*(force m u i ⬝ᵥ x))) := by
  rw [force,sum_dotProduct,Finset.mul_sum]
  apply tendsto_finsetSum
  intro j _
  have g : b j ⬝ᵥ z - b i ⬝ᵥ z=γ*((u j-u i) ⬝ᵥ x) := by
    rw [←sub_dotProduct,←axis_diff b o, d,←axis_diff u o]
    simp [mul_sub]
  have w := (known_term m (h.positions 0) h.away i j).lim.mul
    ((l.normal_limit a j).sub (l.normal_limit a i))
  rw [g] at w
  rw [smul_dotProduct,smul_eq_mul,mul_left_comm]
  exact w

lemma arrival (a : ∀ i,u i ⬝ᵥ z = r) (d : axis b o z=γ • axis u o x) (i : ι) :
    Gain 1 (fun t=>axis (q t) o z i - axis b o z i) (γ * axis (force m u) o x i/2) := by
  have f (k : ι) := settle (h.normal l a k) (tide_axis h l a d k)
  unfold Gain at *
  convert (f i).sub (f o) using 2
  · simp only [axis,height,sub_dotProduct];ring
  simp only [axis,sub_dotProduct];ring

lemma transverse_law (e : CenteredLine m u μ) (a : ∀ i,u i ⬝ᵥ z=r)
    (d : axis b o z=γ • axis u o x) (y : Image q o z dd) (k : ℝ) :
    row (dd k) 1 = (γ*μ/2) • axis u o x := by
  funext i
  have w := (((y i).sub (echo_const (axis b o z i))).gain.mp (arrival h l a d i)).2 k
  rw [map_sub,PowerSeries.coeff_C,e.axis_eq] at w
  simp only [one_ne_zero,ite_false,sub_zero,Pi.smul_apply,smul_eq_mul] at w
  change atₚ 1 (dd k i) = γ*μ/2*axis u o x i
  rw [w];ring

end Firth
