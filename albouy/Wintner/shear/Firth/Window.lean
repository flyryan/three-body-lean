module

public import Firth.Picture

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
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}

variable (h : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (e : CenteredLine m u μ)
    (a₀ : Alignment u b o x y z α β γ) (p : Plot (axis u o x) (axis b o y) L)
include h l f e a₀ p

lemma compile :
    ∃ pp bb dd jj, Layout m (axis u o x) (axis b o y) L β γ pp bb dd jj := by
  obtain ⟨pp,bb,dd,g⟩ := picture h l f e a₀.line a₀.orthogonal a₀.along
  obtain ⟨jj,k⟩ := weights h (axis u o x)
  have d := (p.arrangement u).mpr a₀.initial
  have v₀ := (p.arrangement b).mpr a₀.rate
  have r := centered_force e d
  have s := limit_res l d v₀ r
  refine ⟨pp,bb,dd,jj,?_,transfer h s d g.along k p.sep,
    transfer h s d g.across.shift k p.sep,transfer h s d g.far.shift k p.sep,?_⟩
  · intro t
    refine ⟨p,a₀.positive.ne',g.p₀ t,⟨α-μ*t,?_⟩,g.b₀ t,g.d₀ t,
      ⟨γ*μ/2,?_⟩,k.start h a₀.line a₀.orthogonal.en t,
      actual_norm h a₀.orthogonal p.sep g.along g.across g.far k t,g.flat t⟩
    · rw [g.p₁]
      intro i j
      linear_combination a₀.shear i j
    rw [g.d₁]
    intro i j; simp [mul_sub]
  · intro i
    have w := L.drop (force m u) i x
    rw [r,Pi.zero_apply,zero_dotProduct] at w
    exact (congrArg (fun a => L.err a i) (funext g.zero)).trans w.symm

theorem immutable (w : Regular (dirs (axis u o x) (axis b o y)).card β) :
    Chords.LocalAffine I q := by
  obtain ⟨pp,bb,dd,jj,d⟩ := compile h l f e a₀ p
  have g : Lower m (axis u o x) (axis b o y) L (dirs (axis u o x) (axis b o y)).card := by
    generalize (dirs (axis u o x) (axis b o y)).card = n at *
    cases n with
    | zero => intro k hk;omega
    | succ n => exact (d.build w).2
  have s := (p.arrangement u).mpr a₀.initial
  exact confined h (lock h s (fun _ => g.invariant p)
    (limit_res l s ((p.arrangement b).mpr a₀.rate) (centered_force e s)))

omit p in
lemma local_chart (np : ¬Plane I q)
    (w : Regular (dirs (axis u o x) (axis b o y)).card β) :
    Chords.LocalAffine I q := by
  obtain ⟨i,j,d⟩ := section_area h l np a₀.line a₀.orthogonal o
  have t := cross_area d a₀.along
  have y₀ : Plot (axis u o x) (axis b o y) (frame t) :=
    ⟨axial_axis a₀.line h.away o,(own t).1,(own t).2,t⟩
  exact immutable h l f e a₀ y₀ w

end Firth
