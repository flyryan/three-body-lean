module

public import Firth.Answer
public import Beam.Answer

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
open Chords

/-- Ordered endpoints for all affine stencils. The coordinates below are the
    projections at the two ends of the interval of regular line directions. -/
def Node (r s : ℝ) :=
  (r=0 ∧ 0≤s ∧ s≤1) ∨ (r=1/2 ∧ s=1) ∨ (r=1 ∧ 1≤s ∧ s≤3) ∨ (r=2 ∧ 3≤s ∧ s≤4)

lemma Node.sort (a : Node α β) (b : Node γ r) (k : α < γ) : β ≤ r := by
  rcases a with ⟨_,_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases b with ⟨_,_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> linarith

lemma Node.zero (a : Node 0 β) : 0≤β ∧ β≤1 := by
  rcases a with ⟨_,_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> constructor <;> linarith

lemma Node.one (a : Node α 1) : 0≤α ∧ α≤1 := by
  rcases a with ⟨_,_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> constructor <;> linarith

omit [Fintype ι] in
lemma nodes (p : Design m X Y a o c) (i : ι) : Node (X i) (X i+Y i) := by
  rcases p.form with ⟨d,g⟩|⟨d,e,f,z,g⟩
  · rcases g.labels i with rfl|rfl|rfl|rfl|⟨h,k⟩ <;>
      norm_num [Node,g.ax,g.ay,g.bx,g.by0,g.cx,g.cy,g.dx,g.dy, *]
  rcases g.labels i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Node,g.ax,g.ay,g.bx,g.by0,g.cx,g.cy,g.dx,g.dy,g.ex,g.ey,g.fx,g.fy,g.ox,g.oy]

lemma Node.blend (a : Node α β) (b : Node γ r)
    (k : α < γ) (t : ℝ) (e : t∈Ioo (0:ℝ) 1) :
    (1-t)*α+t*β < (1-t)*γ+t*r :=
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left k (sub_pos.mpr e.2))
    (mul_le_mul_of_nonneg_left (a.sort b k) e.1.le)

omit [Fintype ι] in
lemma interior_line (p : Design m X Y a o c) (e : t∈Ioo (0:ℝ) 1) :
    Function.Injective (Beam.cast X Y t) := by
  intro i j h
  unfold Beam.cast at h
  rcases lt_trichotomy (X i) (X j) with k|k|k
  · linarith [(nodes p i).blend (nodes p j) k t e]
  · exact p.unique k (mul_left_cancel₀ e.1.ne' (by linarith))
  linarith [(nodes p j).blend (nodes p i) k t e]

end Firth
