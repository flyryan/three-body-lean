module

public import LineGuard.FourImages

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {T X Y Z : Vec ℝ} {T' X' Y' Z' : Vec F}

lemma grid_ne (i j : Label) (h : i≠j) : grid j-grid i≠0 :=
  (show ∀ i j:Label, i≠j → grid j-grid i≠0 by decide +kernel) i j h

namespace GridAt
variable (g : GridAt A m X l)
include g

lemma length (i j : Label) : Red A |X j-X i| (lengths i j) := by
  unfold lengths
  split
  next h =>
    rw [abs_of_pos (sub_pos.mpr (g.order h))]
    exact (g.atX j).sub (g.atX i)
  next h =>
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (g.order.monotone (le_of_not_gt h)))]
    exact (g.atX i).sub (g.atX j)

lemma edges (i j : Label) (h : i≠j) : Red A (baseEdges X i j) (inverses i j) := by
  have e : lengths i j ≠ 0 := by
    unfold lengths
    split
    · exact grid_ne i j h
    · exact grid_ne j i h.symm
  simpa only [baseEdges,inverses,one_div] using ((Red.one.div (g.length i j) e).pow 3)

lemma M (u : Image A T T') : Image A (gravity m X T) (opM T') :=
  g.atM.step g.edges u

lemma H (u : Image A T T') (v : Image A Y Y') : Image A (pair m X T Y) (opH T' Y') :=
  g.atM.step (fun i j h=> (g.edges i j h).mul
    (((u j).sub (u i)).div ((g.atX j).sub (g.atX i)) (grid_ne i j h))) v

lemma mark : Red A (tr (gravity m X)) (tr opM) :=
  (((g.M (Image.axis 1)) 1).add ((g.M (Image.axis 2)) 2)).add ((g.M (Image.axis 3)) 3)

lemma mode (u : Image A T T') : Image A (tangent T (gravity m X) l) (tangent T' opM 8) :=
  (g.M u).add (u.scale g.atL)

lemma quadratic (u : Image A T T') : Red A (bend X T (gravity m X)) (bend grid T' opM) :=
  g.atX.det u (g.M u)

lemma cubic (u : Image A T T') : Red A (knot X T (pair m X)) (knot grid T' opH) :=
  (g.atX.det u (g.H u u)).div (.nat 8) (by decide)

lemma other (u : Image A T T') : Red A (obstruction X T (gravity m X) (pair m X) l)
    (obstruction grid T' opM opH 8) := by
  have r : Red A (ratio (gravity m X) l) (ratio opM 8) :=
    (((Red.nat 7).mul (g.mark.add g.atL)).add ((Red.nat 37).mul g.atL)).div (.nat 60) (by decide)
  have v:=g.H u u
  have b:=g.mode u
  have a₁:=(g.atX.det u (g.mode v)).neg.div (.nat 96) (by decide)
  have a₂:=(g.atX.det u (g.H u b)).div (.nat 20) (by decide)
  have a₃:=(g.atX.det b v).div (.nat 16) (by decide)
  exact ((a₁.add a₂).add a₃).sub (r.mul (g.cubic u))
end GridAt

end LineGuard
