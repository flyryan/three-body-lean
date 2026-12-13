module

public import ThreeBody.SpaceNewtonTransportFlatten

/-! # Integer encoding and endpoint checks for the response matrix. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}

structure Column where
  pos : Lines
  poles : Vec

structure Bundle where
  g : Panel
  columns : Table Column

def Bundle.col (b : Bundle) (i : Axis) := atKey b.columns i

def direction (i : Axis) : Search.Point :=
  fun j => if ((6:Fin 7),j) = i then 1 else 0

def pick (q v : Positions) (w : Search.Point) (i : Axis) : ℚ :=
  (![q.1,q.2.1,q.2.2,v.1,v.2.1,v.2.2,w] : Fin 7 → Search.Point) i.1 i.2

lemma pick_cast (q v : Positions) (w : Search.Point) (i : Axis) :
    (pick q v w i : ℝ) = flat (realize q) (realize v) (point w) i := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> rfl

def Column.start (g : Panel) (c : Column) (j : Axis) : Axis → ℚ :=
  pick (initial g.scale 1 c.pos) (initial g.scale g.span (differentiate c.pos))
    (direction j)

def Column.stop (g : Panel) (c : Column) (j : Axis) : Axis → ℚ :=
  pick (terminal g.scale 1 c.pos) (terminal g.scale g.span (differentiate c.pos))
    (direction j)

def divisor (g : Panel) : ℕ := g.scale * g.span.num.natAbs

@[noinline] def matrix (b : Bundle) : Square :=
  let cols := tab (fun j => tab (Column.stop b.g (b.col j) j))
  save fun i j => ⌊(divisor b.g:ℚ) * atKey (atKey cols j) i⌋

lemma matrix_eq (b : Bundle) (i j : Axis) :
    read (matrix b) i j = ⌊(divisor b.g:ℚ) * Column.stop b.g (b.col j) j i⌋ := by
  simp only [matrix,read_save,atKey_tab]

def Starts (b : Bundle) : Prop :=
  ∀ j i, Column.start b.g (b.col j) j i = if i = j then 1 else 0

instance (b : Bundle) : Decidable (Starts b) := by
  unfold Starts
  infer_instance

def Ends (b : Bundle) (A : Square) : Prop :=
  0 < divisor b.g ∧ ∀ j i,
    ((read A i j:ℤ):ℚ) / divisor b.g = Column.stop b.g (b.col j) j i

instance (b : Bundle) (A : Square) : Decidable (Ends b A) := by
  unfold Ends
  infer_instance

variable {b : Bundle}

theorem Starts.eq (h : Starts b) (j i : Axis) :
    flat (curve b.g.scale (b.col j).pos 0)
      ((b.g.span:ℝ)⁻¹ • curve b.g.scale (differentiate (b.col j).pos) 0)
      (point (direction j)) i = if i = j then 1 else 0 := by
  have hh := congrArg (fun q : ℚ => (q:ℝ)) (h j i)
  rw [Column.start,pick_cast,initial_ok,initial_ok,Rat.cast_one,inv_one,one_smul] at hh
  simpa only [apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero] using hh

theorem Ends.eq (h : Ends b H) (j i : Axis) :
    (read H i j:ℝ) / divisor b.g = flat (curve b.g.scale (b.col j).pos 1)
      ((b.g.span:ℝ)⁻¹ • curve b.g.scale (differentiate (b.col j).pos) 1)
      (point (direction j)) i := by
  have hh := congrArg (fun q : ℚ => (q:ℝ)) (h.2 j i)
  simpa only [Column.stop,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,pick_cast,
    terminal_ok,Rat.cast_one,inv_one,one_smul] using hh

end Transport

end Newton

end ThreeBody.Space
