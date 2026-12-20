module

public import Firth.Central
public import Firth.Build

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

omit [Fintype ι] in
lemma off_echo {p : ℝ → ι → ℝ} (h : ∀ i,Echo (fun t=>p t i) (fun z=>pp z i))
    (L : Grid ι) (i : ι) : Echo (fun t=>L.err (p t) i) (fun z=>off L (pp z) i) :=
  (((h i).sub (h L.o)).sub (((h L.a).sub (h L.o)).mul (echo_const (L.p i)))).sub
    (((h L.c).sub (h L.o)).mul (echo_const (L.r i)))

lemma project_rel (L : Grid ι) (u : Row ι ℝ) (o i : ι) (x : V ℝ) :
    L.res u i ⬝ᵥ x = L.err (axis u o x) i := by
  rw [L.drop]
  simp only [Grid.err,axis_diff,sub_dotProduct,Beam.angle]

lemma residual_axis (p : Image (atScale q) o x pp) (L : Grid ι) (i : ι) :
    Echo (fun t => (L.res (q t) i ⬝ᵥ x)/t) (fun z => off L (pp z) i) := by
  apply (off_echo (p:=fun t=>axis (atScale q t) o x) p L i).congr
  filter_upwards with t
  rw [←project_rel,atScale,map_smul,Pi.smul_apply,smul_dotProduct,smul_eq_mul,div_eq_inv_mul]

def Projection (L : Grid ι) (q : ℝ→Row ι ℝ) (x : V ℝ) (i : ι) : ℝ→ℝ :=
  fun t => L.res (q t) i ⬝ᵥ x

lemma projected_deriv {p : Row ι ℝ} (h : HasDerivAt q p t)
    (L : Grid ι) (x : V ℝ) (i : ι) :
    HasDerivAt (Projection L q x i) (L.res p i ⬝ᵥ x) t :=
  Four.dot_deriv (hasDerivAt_pi.mp (L.res.hasFDerivAt.comp_hasDerivAt t h) i) x

lemma projected_lim (h : Tendsto (fun t=>L.res (q t)) atTop (𝓝 0))
    (x : V ℝ) (i : ι) : Tendsto (Projection L q x i) atTop (𝓝 0) := by
  unfold Projection
  simpa only [Pi.zero_apply,zero_dotProduct] using limit_dot (tendsto_pi_nhds.mp h i) x

lemma projection_drive (m : ι→ℝ) (p : Image (atScale q) o x pp)
    (k : Weights q X jj) (w : Function.Injective X) (L : Grid ι) (i : ι) :
    Echo (Projection L (fun t => force m (atScale q t)) x i)
      (fun z => off L (Strait.push m X (jj z) (pp z)) i) := by
  refine (off_echo (p:=fun t=>angle (force m (atScale q t)) x)
    (acceleration m p k w) L i).congr ?_
  filter_upwards with t
  rw [Projection,L.drop]

lemma projection_scale (q : ℝ→Row ι ℝ) (m : ι→ℝ) (L : Grid ι) (x : V ℝ)
    (i : ι) {t : ℝ} (ht : 0<t) :
    Projection L (fun t => force m (atScale q t)) x i t/t/t =
    Projection L (fun t => force m (q t)) x i t := by
  have b : force m (q t)= t⁻¹ • t⁻¹ • force m (atScale q t) := by
    funext j k
    simp only [←force_scale q m _ _ ht,div_eq_inv_mul,Pi.smul_apply,smul_eq_mul]
  simp only [Projection,b,map_smul,Pi.smul_apply,smul_dotProduct,smul_eq_mul,div_eq_inv_mul]

end Firth
