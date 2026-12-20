module

public import Firth.Drive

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
variable {μ : ℝ}

lemma transfer (h : Separate m I q v u)
    (l : Tendsto (fun t => L.res (q t)) atTop (𝓝 0)) (f : L.res u=0)
    (p : Image (atScale q) o x pp) (k : Weights q X jj) (w : Function.Injective X) :
    Rule m X jj pp L := by
  intro i n e c a d s
  have b : Gain n (Projection L (fun t=>force m (atScale q t)) x i) c := by
    rw [(projection_drive m p k w L i).gain]
    simp only [off_read]
    exact ⟨a,d⟩
  have g : Gain (n+2) (Projection L (fun t=>force m (q t)) x i) c :=
    b.shift.shift.congr ((eventually_gt_atTop (0:ℝ)).mono fun _ ht=>
      projection_scale q m L x i ht)
  have l' : Tendsto (fun t=>L.res (v t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,f] using (L.res.continuous.tendsto u).comp h.speeds
  have r : Gain n (Projection L q x i) (c/(((n:ℝ)+1)*n)) :=
    g.twice e (h.late.mono fun t ht => projected_deriv (h.run.first t ht) L x i)
      (h.late.mono fun t ht => projected_deriv (h.run.second t ht) L x i)
      (projected_lim l x i) (projected_lim l' x i)
  have y := ((residual_axis p L i).gain.mp r.shift).2 s
  rw [off_read] at y
  rw [y,mul_div_cancel₀ _ (by positivity)]

lemma centered_force (h : CenteredLine m u μ) (l : L.res u=0) :
    L.res (force m u)=0 := by
  funext i
  have a := congrFun l i
  rw [Grid.distance] at a ⊢
  rw [h L.o L.a,h L.o L.c,show force m u i=μ • (u i-u L.o) + force m u L.o from
    sub_eq_iff_eq_add.mp (h L.o i)]
  change u i-_=0 at a
  rw [sub_eq_zero.mp a,Pi.zero_apply]
  module

lemma limit_res (l : Gives m q u b) (d : L.res u=0)
    (e : L.res b=0) (k : L.res (force m u)=0) :
    Tendsto (fun t=>L.res (q t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,corrected,map_add,map_sub,map_smul,d,e,k,smul_zero,
    sub_zero,add_zero] using (L.res.continuous.tendsto b).comp l.tend

end Firth
