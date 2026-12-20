module

public import Strait.Coordinates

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

variable (j₀ : Alignment u b o x y z α β γ)
include j₀

omit [Fintype ι] in
lemma Alignment.initial : Chords.Placed (axis u o x) (axis b o y) u := by
  refine ⟨x,0,fun i j => ?_⟩
  rw [axis_diff,sub_dotProduct,smul_zero,add_zero]
  exact j₀.line i j

omit [Fintype ι] in
lemma Alignment.rate : Chords.Placed (axis u o x) (axis b o y) b := by
  refine ⟨α • x+γ • z,β • x+y,fun i j => ?_⟩
  have h := j₀.orthogonal.resolve (b i-b j)
  rw [←axis_diff b o x,←axis_diff b o y,←axis_diff b o z,j₀.along,j₀.shear i j] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  refine h.trans ?_
  module

omit j₀ in
lemma launch {s : ℝ} (p : Four.Physical m I q v) (r : s∈I) (f : ∀ᶠ u in 𝓝 s,leanOn (q u))
    (a : Alignment (q s) (v s) o x y z α β γ)
    (l : Plot (axis (q s) o x) (axis (v s) o y) L) :
    ∃ P B D J,Ledger m (axis (q s) o x) (axis (v s) o y) L α β γ P B D J := by
  obtain ⟨B,b,b₀,b₁⟩ := open_column p r a.line a.orthogonal.ef o
  obtain ⟨D,d,d₀,d₁⟩ := open_column p r a.line a.orthogonal.ez o
  refine ⟨column q v s o x,B,D,cubes q (axis (q s) o x) s,l,a.positive.ne',
    column_origin _ _ _ _ _,?_,b₀,d₀.trans a.along,b₁,d₁,first_cube p r o a.line a.orthogonal.en,
    radial_norm p r a.orthogonal l.sep b d,actual_lift p r o x l.sep,?_,?_,
    volume p r f o x y z b d⟩
  · rw [column_next p r];exact a.shear
  · rw [←b];exact actual_lift p r o y l.sep
  rw [←d];exact actual_lift p r o z l.sep

omit j₀ in
theorem local_chart (p : Four.Physical m I q v) (r : t∈I) (f : ∀ᶠ u in 𝓝 t,leanOn (q u))
    (np : ¬Plane I q) (a : Alignment (q t) (v t) o x y z α β γ)
    (g : Regular (dirs (axis (q t) o x) (axis (v t) o y)).card β) :
    Chords.LocalAffine I q := by
  obtain ⟨i,j,u⟩ := transverse p r np a.line a.orthogonal o
  have h := cross_area u a.along
  have e : Plot (axis (q t) o x) (axis (v t) o y) (frame h) :=
    ⟨axial_axis a.line (p.apart _ r) o,(own h).1,(own h).2,h⟩
  obtain ⟨P,B,D,J,l⟩ := launch p r f a e
  exact l.affine g p r a.initial a.rate

end Strait
