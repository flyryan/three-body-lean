module

public import ThreeBody.SpatialNominalInputs

/-! # Comparing tight report intervals with the predicted radii -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Nominal

/-- Horner's rule at the nominal parameter, 1/2. -/
def half : List ℤ → ℚ
  | [] => 0
  | a :: l => (a:ℚ) + 1/2*half l

lemma cast_half (l : List ℤ) :
    (half l:ℝ) = Seven.evalTail (1/2) l := by
  induction l with
  | nil => simp [half,Seven.evalTail]
  | cons a l ih => simp [half,Seven.evalTail,ih]

def prediction (o : Seven.Output) := ((o.head:ℚ)+1/2*half o.tail)/2^96

def radius (o : Seven.Output) := (o.radius:ℚ)/2^96

lemma cast_prediction (o : Seven.Output) :
    (prediction o:ℝ) = o.center (1/2) := by
  simp [prediction,Seven.Output.center,Seven.base,cast_half]
  norm_num

lemma cast_radius (o : Seven.Output) :
    (radius o:ℝ) = o.width := by
  simp [radius,Seven.Output.width,Seven.base]
  norm_num

def fits (o : Seven.Output) (l r : ℚ) : Bool :=
  decide (prediction o - radius o / 6 ≤ l ∧ r ≤ prediction o + radius o / 6)

lemma sixth {o : Seven.Output} {l r : ℚ} {a : ℝ} (hf : fits o l r = true)
    (ha : a ∈ Ioo (l:ℝ) (r:ℝ)) : |a - o.center (1/2)| < o.width / 6 := by
  have hx : (prediction o:ℝ) - (radius o:ℝ) / 6 ≤ (l:ℝ) ∧
      (r:ℝ) ≤ (prediction o:ℝ) + (radius o:ℝ) / 6 := by
    unfold fits at hf
    exact_mod_cast of_decide_eq_true hf
  rw [cast_prediction,cast_radius] at hx
  rw [abs_lt]
  constructor <;> linarith only [ha.1,ha.2,hx.1,hx.2]

lemma enclosed {o : Seven.Output} {a : ℝ}
    (h : |a-o.center (1/2)| < o.width/6) : o.encloses (1/2) a := by
  unfold Seven.Output.encloses
  linarith only [abs_nonneg (a-o.center (1/2)),h]

end Newton.Nominal

end ThreeBody.Space
