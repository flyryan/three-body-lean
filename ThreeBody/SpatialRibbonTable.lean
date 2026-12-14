module

public import ThreeBody.SpaceNewtonRibbonPhysical
public import ThreeBody.SpatialNominalAgreement

/-! # The fourteen fixed targets made from the exact coefficients -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- The integer scale is an arbitrary positive multiple of the
denominator of the published time and distance polynomials. -/
def units (m : ℕ) := m*2^96

def scaled (m : ℕ) (o : Seven.Output) := Local.times m (o.head :: o.tail)

def tolerance (o : Seven.Output) : ℚ := o.radius/2^96

def target (m : ℕ) (i : Fin 7) : Target :=
  let z := Seven.data i
  ⟨(Nominal.proposed i).label,scaled m z.time,scaled m z.distance,
    tolerance z.time,tolerance z.distance⟩

def targets (m : ℕ) : List Target := List.ofFn (target m)

lemma count (m : ℕ) : (targets m).length = 7 := by simp [targets]

lemma at_index (m : ℕ) (i : Fin 7) :
    (targets m).get (i.cast (count m).symm) = target m i := by
  fin_cases i <;> rfl

lemma ev_eq (q : List ℤ) (x : ℝ) : Local.ev q x = Seven.evalTail x q := by
  induction q with
  | nil => rfl
  | cons c q ih => rw [Local.ev,Seven.evalTail,ih]

lemma scaled_eq (hm : 0 < m) (o : Seven.Output) (x : ℝ) :
    timeValue (units m) (scaled m o) x = o.center x := by
  rw [timeValue,scaled,Local.times_ev,Local.ev,ev_eq,Seven.Output.center,
    units,Seven.base]
  push_cast
  field_simp

lemma tolerance_eq (o : Seven.Output) : (tolerance o:ℝ) = o.width := by
  rw [tolerance,Seven.Output.width,Seven.base]
  norm_num

end ThreeBody.Space.Newton.Ribbon.SevenRun
