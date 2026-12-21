module

public import LinePath.Windows

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
variable {μ : Vec ℝ} {x y l a b δ t p g r : ℝ}
local notation "J₀" => (sites x y)
local notation "D₀" => (EqualStep.shape 1 t)
local notation "M₀" => (gravity μ J₀)
local notation "H₀" => (pair μ J₀)

def quad (μ X : Vec ℝ) (δ t : ℝ) :=
  bend X (EqualStep.shape δ t) (gravity μ X)

def cub (μ X : Vec ℝ) (l δ t : ℝ) :=
  obstruction X (EqualStep.shape δ t) (gravity μ X) (pair μ X) l

lemma two (μ X : Vec ℝ) : Everywhere 2 (quad μ X 1) :=
  Fan.direction.volume (Fan.direction.force μ X) X

lemma three (μ X : Vec ℝ) (l : ℝ) : Everywhere 3 (cub μ X l 1) := by
  have t:=Fan.direction
  have z:=t.shear t μ X
  have u:=t.shift μ X l
  exact (((t.volume (z.shift μ X l) X).opp.over 96).plus
      ((t.volume (t.shear u μ X) X).over 20) |>.plus
      ((u.volume z X).over 16)).minus
        (((t.volume z X).over 8).byConst (ratio (gravity μ X) l))

def tiltedTest (μ : Vec ℝ) (x y l t : ℝ) : Prop :=
  let X:=sites x y
  knot X (EqualStep.shape 1 t) (pair μ X)≠0 ∧
  rejectsTilt (rates (ledger μ x y l (1/2) t 0))

def flatTest (μ : Vec ℝ) (x y l t : ℝ) : Prop :=
  quad μ (sites x y) 1 t≠0 ∧
  rejectsFlat (rates (ledger μ x y l 0 t (lowPitch μ x y t)))

/-- A finite exclusion in the ordered central chart. -/
structure Pass (μ : Vec ℝ) (x y l : ℝ) : Prop where
  atEnd : quad μ (sites x y) 0 1 ≠0
  farEnd : cub μ (sites x y) l 0 1 ≠0
  halves : Crossing 2 (quad μ (sites x y) 1) (tiltedTest μ x y l)
  flats : Crossing 3 (cub μ (sites x y) l 1) (flatTest μ x y l)

lemma not_last (e : Pass μ x y l) (bal : Balanced μ x y l)
    (f : Family μ x y l a b δ t p g) : δ≠0 := by
  rintro rfl
  have ht:=f.depth.resolve_left (not_not.mpr rfl)
  have c:=f.adjust (inv_ne_zero ht)
  rw [mul_zero,inv_mul_cancel₀ ht] at c
  obtain ⟨j,_,k⟩:=c.low bal
  exact e.farEnd (k ((mul_eq_zero.mp j).resolve_right e.atEnd))

theorem Pass.excludes (e : Pass μ x y l) (i : 2<x) (j : x<y) (bal : Balanced μ x y l)
    (f : Family μ x y l a b δ t p g) : False := by
  have z:=not_last e bal f
  have c:=f.adjust (inv_ne_zero z)
  rw [inv_mul_cancel₀ z] at c
  by_cases h : b=0
  · subst b
    exact dismiss_flat i j bal c (fun w=>exhaustive (by decide) (three μ J₀ l) e.flats w)
  · exact dismiss_tilt i j bal c h (fun w=>exhaustive (by decide) (two μ J₀) e.halves w)

end LinePath
