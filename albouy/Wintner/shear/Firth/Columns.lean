module

public import Firth.Gain
public import Beam.CrossSection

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

def Image (q : ℝ→Row ι ℝ) (o : ι) (x : V ℝ) (pp : ℝ→ι→ps) :=
  ∀ i, Echo (fun t => axis (q t) o x i) (fun z => pp z i)

def Weights (q : ℝ→Row ι ℝ) (X : ι→ℝ) (jj : ℝ→ι→ι→ps) :=
  ∀ i j, Echo (cube (atScale q) X i j) (fun z => jj z i j)

omit [Fintype ι] in
lemma axis_shift (q : ℝ→Row ι ℝ) (o : ι) (x : V ℝ) (i : ι) (t : ℝ) :
    axis (atScale q t) o x i=axis (q t) o x i/t := by
  simp only [axis,atScale,Pi.smul_apply,←smul_sub,smul_dotProduct,smul_eq_mul,div_eq_inv_mul]

omit [Fintype ι] in
lemma Image.shift (h : Image q o x pp) :
    Image (atScale q) o x (fun z=>bump (pp z)) := by
  intro i
  simpa only [axis_shift,bump] using (h i).shift

omit [Fintype ι] in
lemma limit_axis (a : Tendsto q atTop (𝓝 u)) (o i : ι) (x : V ℝ) :
    Tendsto (fun t => axis (q t) o x i) atTop (𝓝 (axis u o x i)) :=
  limit_dot ((tendsto_pi_nhds.mp a i).sub (tendsto_pi_nhds.mp a o)) x

omit [Fintype ι] in
lemma Image.origin (h : Image q o x pp)
    (w : ∀ i, Tendsto (fun t => axis (q t) o x i) atTop (𝓝 (X i))) (z : ℝ) :
    row (pp z) 0 = X := funext fun i => (h i).init (w i) z

variable (h : Separate m I q v u)
include h

lemma images (o : ι) (x : V ℝ) : ∃ pp, Image (atScale q) o x pp := by
  have k (i : ι) (n : ℕ) : Known n (fun t => axis (atScale q t) o x i) (axis u o x i) :=
    known_dot (X:=fun t => atScale q t i - atScale q t o)
      (Y:=fun _ => x) (x:=u i-u o) (y:=x)
      (fun j => (h.positions n i j).sub (h.positions n o j)) (fun j => known_const _ _)
  choose pp hp using fun i => of_full (f₁:=fun t => axis (atScale q t) o x i)
    (fun n => (k i n).ready)
  exact ⟨fun z i => pp i z,hp⟩

lemma transverse_images (l : Gives m q u b) (a : ∀ i,u i ⬝ᵥ y = r) (o : ι) :
    ∃ pp, Image q o y pp := by
  have k (i : ι) : Full (fun t => axis (q t) o y i) := by
    apply Head.full
    apply Head.congr ((h.normal_head l a i).sub (h.normal_head l a o))
    filter_upwards with t
    simp [axis,height,sub_dotProduct]
  choose pp hp using fun i => of_full (k i)
  exact ⟨fun z i => pp i z,hp⟩

lemma weights (X : ι→ℝ) : ∃ jj, Weights q X jj := by
  have w (i j : ι) (n : ℕ) : Known n (cube (atScale q) X i j)
      (|X j-X i|^3 * (len (u j-u i))⁻¹^3) :=
    known_term (fun j => |X j-X i|^3) (h.positions n) h.away i j
  choose jj hj using fun i j=>of_full (f₁:=cube (atScale q) X i j) fun n=>(w i j n).ready
  exact ⟨fun z i j=>jj i j z,hj⟩

end Firth
